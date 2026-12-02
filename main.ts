// Nonogram solver — "DLX Tutup Tepat" (exact cover + Algorithm X).
//
// Model: every row and every column must take exactly one placement of its
// clue blocks, and the row placements and column placements must agree on
// every cell. That is an exact-cover problem: choose one placement per line
// so that each cell is covered consistently. We solve it the Algorithm X way:
//   * propagate — for each line, intersect all of its still-possible
//     placements (computed exactly by a block DP, never enumerated) and fix
//     every cell that is filled (resp. empty) in all of them;
//   * branch — when propagation stalls, pick the line with the fewest
//     remaining placements (the Algorithm X "shortest column" rule) and try
//     each of its placements in turn.
// Placement counts come from the same DP (capped); placements are only
// enumerated lazily for the chosen branching line, so lines with astronomic
// placement counts never need enumeration and the search stays exact.
// Deterministic: fixed branch order, no randomness; a wall-clock budget
// only decides when to fall back to the best partial grid found so far.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const START_MS = Date.now();
const GLOBAL_BUDGET_MS = 54000; // whole set must finish inside 60 s
const PER_PUZZLE_MS = 6000; // ~5 s per puzzle, plus leftover global budget
const NODE_LIMIT = 250000;
const COUNT_CAP = 1000000000;
const BRANCH_ENUM_LIMIT = 64;

// Shared scratch for the line DP tables. Oracle calls are strictly
// sequential and every table is fully recomputed (or cleared) before it is
// read, so sharing is safe — and it avoids ~14us of allocation per line
// analysis, which was the dominant cost. Fixed stride SKS covers any line
// up to MAX_LINE cells with up to MAX_BLOCKS blocks; longer lines fall back
// to per-call allocations (the competition caps lines at 70 cells).
const MAX_LINE = 200;
const MAX_BLOCKS = 40;
const SKS = MAX_BLOCKS + 1;
const SSZ = (MAX_LINE + 2) * SKS;
const SCR_FEAS = new Int8Array(SSZ);
const SCR_CNT = new Float64Array(SSZ);
const SCR_BCNT = new Float64Array(SSZ);
const SCR_FWD = new Float64Array(SSZ);
const SCR_REACH = new Uint8Array(SSZ);
const SCR_AFTER = new Int16Array(SSZ);
const SCR_SUF = new Uint8Array(MAX_LINE + 1);
const SCR_FILLED = new Float64Array(MAX_LINE);

// ---------- puzzle parsing ----------
interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (l: string | undefined): number[] => {
    const t = (l ?? '').trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let y = 0; y < height!; y++) rows.push(clue(lines[1 + y]));
  const cols: number[][] = [];
  for (let x = 0; x < width!; x++) cols.push(clue(lines[1 + height! + x]));
  return { width: width!, height: height!, rows, cols };
}

// ---------- one line: exact block DP ----------
// known: -1 unknown, 0 empty, 1 filled.
interface LineAnalysis {
  ok: boolean;
  count: number;
  fillPossible: Uint8Array;
  emptyPossible: Uint8Array;
}

interface LineOracle {
  analyse(): LineAnalysis;
  countAll(): number;
  enumerate(limit: number): Int8Array[];
  // Uncapped (double) counts: total completions and, per cell, completions
  // in which the cell is filled. Used to pick a balanced branching cell.
  fillCounts(): { total: number; filled: number[] };
}

function lineOracle(n: number, clue: number[], known: Int8Array): LineOracle {
  const k = clue.length;
  const KS = SKS;
  const SZ = (n + 2) * KS;
  const useScratch = n <= MAX_LINE && k <= MAX_BLOCKS;
  // sufEmpty[pos]: cells pos..n-1 can all be empty.
  const sufEmpty: Uint8Array = useScratch ? SCR_SUF : new Uint8Array(n + 1);
  sufEmpty[n] = 1;
  for (let i = n - 1; i >= 0; i--) sufEmpty[i] = known[i] !== 1 && sufEmpty[i + 1] === 1 ? 1 : 0;
  // afterTab[pos][blk]: position just past block blk placed at pos (skipping
  // the mandatory separator cell), -1 when it cannot start at pos. Memoised
  // once per oracle, so the DP loops below never rescan block cells.
  const afterTab: Int16Array = useScratch ? SCR_AFTER : new Int16Array(SZ);
  afterTab.fill(-2, 0, SZ);
  function blockAfter(pos: number, blk: number): number {
    const a = pos * KS + blk;
    const m = afterTab[a]!;
    if (m !== -2) return m;
    const b = clue[blk]!;
    let r = -1;
    if (pos + b <= n) {
      r = pos + b === n ? n : pos + b + 1;
      for (let i = pos; i < pos + b; i++) {
        if (known[i] === 0) {
          r = -1;
          break;
        }
      }
      if (r >= 0 && pos + b < n && known[pos + b] === 1) r = -1;
    }
    afterTab[a] = r;
    return r;
  }
  // Feasibility table, filled bottom-up (pos descending, blk descending):
  // feas[pos][blk] depends only on larger positions, so one pass suffices
  // with no recursion and no per-state function calls.
  const feas: Int8Array = useScratch ? SCR_FEAS : new Int8Array(SZ);
  let feasDone = false;
  function computeFeas(): void {
    if (feasDone) return;
    feasDone = true;
    for (let pos = n; pos >= 0; pos--) {
      for (let blk = k; blk >= 0; blk--) {
        const a = pos * KS + blk;
        if (blk === k) {
          feas[a] = sufEmpty[pos]!;
          continue;
        }
        if (pos >= n) {
          feas[a] = 0;
          continue;
        }
        let r = 0;
        if (known[pos] !== 1 && feas[(pos + 1) * KS + blk] === 1) r = 1;
        if (r === 0) {
          const after = blockAfter(pos, blk);
          if (after >= 0 && feas[after * KS + blk + 1] === 1) r = 1;
        }
        feas[a] = r;
      }
    }
  }
  function feasible(pos: number, blk: number): boolean {
    computeFeas();
    return feas[pos * KS + blk] === 1;
  }
  // Capped completion counts, same bottom-up order.
  const cnt: Float64Array = useScratch ? SCR_CNT : new Float64Array(SZ);
  let cntDone = false;
  function computeCount(): void {
    if (cntDone) return;
    cntDone = true;
    for (let pos = n; pos >= 0; pos--) {
      for (let blk = k; blk >= 0; blk--) {
        const a = pos * KS + blk;
        if (blk === k) {
          cnt[a] = sufEmpty[pos]!;
          continue;
        }
        if (pos >= n) {
          cnt[a] = 0;
          continue;
        }
        let c = 0;
        if (known[pos] !== 1) c += cnt[(pos + 1) * KS + blk]!;
        const after = blockAfter(pos, blk);
        if (after >= 0) c += cnt[after * KS + blk + 1]!;
        if (c > COUNT_CAP) c = COUNT_CAP;
        cnt[a] = c;
      }
    }
  }
  function countAll(): number {
    computeCount();
    return cnt[0]!;
  }

  function analyse(): LineAnalysis {
    const fillPossible = new Uint8Array(n);
    const emptyPossible = new Uint8Array(n);
    // One bottom-up pass computing feasibility AND capped counts together.
    if (!feasDone || !cntDone) {
      feasDone = true;
      cntDone = true;
      for (let pos = n; pos >= 0; pos--) {
        for (let blk = k; blk >= 0; blk--) {
          const a = pos * KS + blk;
          if (blk === k) {
            feas[a] = sufEmpty[pos]!;
            cnt[a] = sufEmpty[pos]!;
            continue;
          }
          if (pos >= n) {
            feas[a] = 0;
            cnt[a] = 0;
            continue;
          }
          const after = blockAfter(pos, blk);
          const emptyOk = known[pos] !== 1 && feas[(pos + 1) * KS + blk] === 1;
          const blockOk = after >= 0 && feas[after * KS + blk + 1] === 1;
          feas[a] = emptyOk || blockOk ? 1 : 0;
          let c = 0;
          if (known[pos] !== 1) c += cnt[(pos + 1) * KS + blk]!;
          if (after >= 0) c += cnt[after * KS + blk + 1]!;
          if (c > COUNT_CAP) c = COUNT_CAP;
          cnt[a] = c;
        }
      }
    }
    if (feas[0] !== 1) return { ok: false, count: 0, fillPossible, emptyPossible };
    // One forward pass over reachable states, marking each cell's
    // possibilities directly from the transitions that use it.
    const reach: Uint8Array = useScratch ? SCR_REACH : new Uint8Array(SZ);
    reach.fill(0, 0, SZ);
    reach[0] = 1;
    for (let pos = 0; pos <= n; pos++) {
      for (let blk = 0; blk <= k; blk++) {
        if (reach[pos * KS + blk] === 0) continue;
        if (pos >= n) continue;
        if (blk === k) {
          // Past the last block: every remaining cell is empty.
          if (known[pos] !== 1 && feas[(pos + 1) * KS + k] === 1) {
            emptyPossible[pos] = 1;
            reach[(pos + 1) * KS + k] = 1;
          }
          continue;
        }
        if (known[pos] !== 1 && feas[(pos + 1) * KS + blk] === 1) {
          emptyPossible[pos] = 1;
          reach[(pos + 1) * KS + blk] = 1;
        }
        const after = blockAfter(pos, blk);
        if (after >= 0 && feas[after * KS + blk + 1] === 1) {
          const b = clue[blk]!;
          for (let i = pos; i < pos + b; i++) fillPossible[i] = 1;
          // The mandatory separator cell right after the block is empty.
          if (pos + b < n) emptyPossible[pos + b] = 1;
          reach[after * KS + blk + 1] = 1;
        }
      }
    }
    return { ok: true, count: cnt[0]!, fillPossible, emptyPossible };
  }

  function enumerate(limit: number): Int8Array[] {
    const out: Int8Array[] = [];
    const cur = new Int8Array(n);
    function rec(pos: number, blk: number): void {
      if (out.length >= limit) return;
      if (blk === k) {
        for (let i = pos; i < n; i++) {
          if (known[i] === 1) return;
          cur[i] = 0;
        }
        out.push(cur.slice());
        return;
      }
      if (pos >= n) return;
      if (known[pos] !== 1 && feasible(pos + 1, blk)) {
        cur[pos] = 0;
        rec(pos + 1, blk);
      }
      if (out.length >= limit) return;
      const after = blockAfter(pos, blk);
      if (after >= 0 && feasible(after, blk + 1)) {
        const b = clue[blk]!;
        for (let i = pos; i < pos + b; i++) cur[i] = 1;
        if (after < n) cur[after - 1] = 0; // separator cell
        rec(after, blk + 1);
      }
    }
    if (feasible(0, 0)) rec(0, 0);
    return out;
  }

  function fillCounts(): { total: number; filled: number[] } {
    const filled: Float64Array = useScratch ? SCR_FILLED : new Float64Array(n);
    filled.fill(0, 0, n);
    // Uncapped backward counts (doubles; ratios stay meaningful at any size),
    // same bottom-up order as the capped counts.
    const bcnt: Float64Array = useScratch ? SCR_BCNT : new Float64Array(SZ);
    for (let pos = n; pos >= 0; pos--) {
      for (let blk = k; blk >= 0; blk--) {
        const a = pos * KS + blk;
        if (blk === k) {
          bcnt[a] = sufEmpty[pos]!;
          continue;
        }
        if (pos >= n) {
          bcnt[a] = 0;
          continue;
        }
        let c = 0;
        if (known[pos] !== 1) c += bcnt[(pos + 1) * KS + blk]!;
        const after = blockAfter(pos, blk);
        if (after >= 0) c += bcnt[after * KS + blk + 1]!;
        bcnt[a] = c;
      }
    }
    const total = bcnt[0]!;
    if (total === 0) return { total, filled: Array.from(filled) };
    computeFeas();
    // Forward counts: ways to reach each state from the start.
    const fwd: Float64Array = useScratch ? SCR_FWD : new Float64Array(SZ);
    fwd.fill(0, 0, SZ);
    fwd[0] = 1;
    for (let pos = 0; pos <= n; pos++) {
      for (let blk = 0; blk <= k; blk++) {
        const f = fwd[pos * KS + blk]!;
        if (f === 0 || blk === k || pos >= n) continue;
        if (known[pos] !== 1 && feas[(pos + 1) * KS + blk] === 1) fwd[(pos + 1) * KS + blk] += f;
        const after = blockAfter(pos, blk);
        if (after >= 0 && feas[after * KS + blk + 1] === 1) fwd[after * KS + blk + 1] += f;
      }
    }
    // Completions where cell i is filled: sum over block placements covering
    // i of (ways to reach the placement) * (ways to complete after it).
    for (let pos = 0; pos < n; pos++) {
      for (let blk = 0; blk < k; blk++) {
        const f = fwd[pos * KS + blk]!;
        if (f === 0) continue;
        const after = blockAfter(pos, blk);
        if (after < 0 || feas[after * KS + blk + 1] !== 1) continue;
        const suffix = bcnt[after * KS + blk + 1]!;
        if (suffix === 0) continue;
        const add = f * suffix;
        const b = clue[blk]!;
        for (let i = pos; i < pos + b; i++) filled[i] += add;
      }
    }
    return { total, filled: Array.from(filled) };
  }

  return { analyse, countAll, enumerate, fillCounts };
}

// ---------- whole puzzle: propagation + Algorithm X search ----------
// Grid cells: -1 unknown, 0 empty, 1 filled. Index y * W + x.
function solvePuzzle(p: Puzzle, deadlineMs: number): Int8Array {
  const puzzleStartMs = Date.now();
  const W = p.width;
  const H = p.height;
  const grid = new Int8Array(W * H).fill(-1);
  let nodes = 0;
  let timedOut = false;
  let best = grid.slice();
  let bestUnknown = W * H;
  // Cached placement count per line (row y = index y, column x = index H+x).
  // analyse() already computes it, so the branching scan reuses it instead
  // of rebuilding an oracle per line. It stays valid because propagate
  // re-analyses every line whose cells changed before it returns; the cache
  // is saved/restored with the grid on backtrack, like the grid itself.
  const lineCount = new Float64Array(H + W).fill(-1);

  function lineKnown(idx: number, isRow: boolean): Int8Array {
    const n = isRow ? W : H;
    const arr = new Int8Array(n);
    for (let i = 0; i < n; i++) arr[i] = grid[isRow ? idx * W + i : i * W + idx]!;
    return arr;
  }

  function setLine(idx: number, isRow: boolean, vals: Int8Array): void {
    const n = isRow ? W : H;
    for (let i = 0; i < n; i++) grid[isRow ? idx * W + i : i * W + idx] = vals[i]!;
  }

  function countUnknown(): number {
    let u = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === -1) u++;
    return u;
  }

  // Intersect every line's placements; fix cells forced in all of them.
  // Work queue: a line is (re)analysed only when one of its cells changed,
  // so a fixpoint pass costs work proportional to the changes, not to the
  // whole grid. `seed` lists the lines to start from (row y = code y,
  // column x = code H + x); null seeds every line, which the first call
  // does. Later calls only seed lines holding a cell the branch just set:
  // every other line is already consistent with the grid, so re-analysing
  // it could not change anything. Returns 'solved' | 'stuck' | 'contradiction'.
  function propagate(seed: number[] | null): string {
    const queue: number[] = [];
    const inQueue = new Uint8Array(H + W);
    const enqueue = (code: number): void => {
      if (!inQueue[code]) {
        inQueue[code] = 1;
        queue.push(code);
      }
    };
    if (seed === null) {
      for (let y = 0; y < H; y++) enqueue(y);
      for (let x = 0; x < W; x++) enqueue(H + x);
    } else {
      for (const code of seed) enqueue(code);
    }
    let head = 0;
    while (head < queue.length) {
      const code = queue[head++]!;
      inQueue[code] = 0;
      const isRow = code < H;
      const idx = isRow ? code : code - H;
      const n = isRow ? W : H;
      const clue = isRow ? p.rows[idx]! : p.cols[idx]!;
      const known = lineKnown(idx, isRow);
      const r = lineOracle(n, clue, known).analyse();
      if (!r.ok) return 'contradiction';
      lineCount[code] = r.count;
      for (let i = 0; i < n; i++) {
        const gi = isRow ? idx * W + i : i * W + idx;
        if (grid[gi] !== -1) continue;
        if (r.fillPossible[i] && !r.emptyPossible[i]) {
          grid[gi] = 1;
          enqueue(isRow ? H + i : i);
        } else if (r.emptyPossible[i] && !r.fillPossible[i]) {
          grid[gi] = 0;
          enqueue(isRow ? H + i : i);
        } else if (!r.fillPossible[i] && !r.emptyPossible[i]) {
          return 'contradiction';
        }
      }
    }
    return countUnknown() === 0 ? 'solved' : 'stuck';
  }

  function search(seed: number[] | null): Int8Array | null {
    if (Date.now() > deadlineMs || nodes >= NODE_LIMIT) {
      timedOut = true;
      return null;
    }
    nodes++;
    const status = propagate(seed);
    if (status === 'contradiction') return null;
    const unk = countUnknown();
    if (unk < bestUnknown) {
      bestUnknown = unk;
      best = grid.slice();
    }
    if (status === 'solved') return grid.slice();
    if (Date.now() > deadlineMs || nodes >= NODE_LIMIT) {
      timedOut = true;
      return null;
    }
    // Algorithm X: branch on the line with the fewest remaining placements.
    let bestLine: { isRow: boolean; idx: number; count: number } | null = null;
    const consider = (isRow: boolean, idx: number): void => {
      const n = isRow ? W : H;
      let hasUnknown = false;
      for (let i = 0; i < n; i++) {
        if (grid[isRow ? idx * W + i : i * W + idx] === -1) {
          hasUnknown = true;
          break;
        }
      }
      if (!hasUnknown) return;
      // Placement count cached by propagate; recompute only if somehow stale.
      let c = lineCount[isRow ? idx : H + idx]!;
      if (c < 0) {
        const clue = isRow ? p.rows[idx]! : p.cols[idx]!;
        c = lineOracle(n, clue, lineKnown(idx, isRow)).countAll();
      }
      if (c <= 1) return;
      if (!bestLine || c < bestLine.count) bestLine = { isRow, idx, count: c };
    };
    for (let y = 0; y < H; y++) consider(true, y);
    for (let x = 0; x < W; x++) consider(false, x);
    if (!bestLine) return null;
    if (process.env.NONO_DEBUG && nodes <= 3) {
      console.error(`node ${nodes} unk=${unk} branch ${bestLine.isRow ? 'R' : 'C'}${bestLine.idx} count=${bestLine.count}`);
    }
    const bl = bestLine;
    const n = bl.isRow ? W : H;
    const clue = bl.isRow ? p.rows[bl.idx]! : p.cols[bl.idx]!;
    const known = lineKnown(bl.idx, bl.isRow);
    if (bl.count <= BRANCH_ENUM_LIMIT) {
      // Try each placement of the most constrained line in turn.
      const completions = lineOracle(n, clue, known).enumerate(bl.count);
      for (const comp of completions) {
        const saved = grid.slice();
        const savedCount = lineCount.slice();
        setLine(bl.idx, bl.isRow, comp);
        // Seed only the lines holding a cell this placement newly set.
        const seed: number[] = [bl.isRow ? bl.idx : H + bl.idx];
        for (let i = 0; i < n; i++) {
          const gi = bl.isRow ? bl.idx * W + i : i * W + bl.idx;
          if (saved[gi] === -1) seed.push(bl.isRow ? H + i : i);
        }
        const r = search(seed);
        if (r) return r;
        grid.set(saved);
        lineCount.set(savedCount);
        if (timedOut) return null;
      }
      return null;
    }
    // Too many placements to enumerate: branch on the most balanced unknown
    // cell of the most constrained line (fill ratio closest to 50/50), trying
    // the majority value first.
    const fc = lineOracle(n, clue, known).fillCounts();
    let bestCell = -1;
    let bestScore = Infinity;
    let bestFillFirst = true;
    for (let i = 0; i < n; i++) {
      if (known[i] !== -1) continue;
      const ratio = fc.total > 0 ? fc.filled[i]! / fc.total : 0.5;
      const score = Math.abs(ratio - 0.5);
      if (score < bestScore) {
        bestScore = score;
        bestCell = i;
        bestFillFirst = ratio >= 0.5;
      }
    }
    if (bestCell < 0) return null;
    const gi = bl.isRow ? bl.idx * W + bestCell : bestCell * W + bl.idx;
    for (const v of bestFillFirst ? [1, 0] : [0, 1]) {
      const saved = grid.slice();
      const savedCount = lineCount.slice();
      grid[gi] = v;
      const r = search([bl.isRow ? bl.idx : H + bl.idx, bl.isRow ? H + bestCell : bestCell]);
      if (r) return r;
      grid.set(saved);
      lineCount.set(savedCount);
      if (timedOut) return null;
    }
    return null;
  }

  const solved = search(null);
  if (process.env.NONO_DEBUG) {
    console.error(
      `puzzle ${W}x${H}: nodes=${nodes} timedOut=${timedOut} solved=${solved !== null} ms=${Date.now() - puzzleStartMs}`,
    );
  }
  const g = solved ?? best;
  for (let i = 0; i < g.length; i++) if (g[i] === -1) g[i] = 0;
  return g;
}

// ---------- driver ----------
function main(): void {
  const ids = readdirSync(INPUT_DIR).sort();
  for (const id of ids) {
    let text: string;
    try {
      text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    } catch {
      continue;
    }
    const puzzleStart = Date.now();
    const deadline = Math.min(START_MS + GLOBAL_BUDGET_MS, puzzleStart + PER_PUZZLE_MS);
    const p = parsePuzzle(text);
    const solved = solvePuzzle(p, deadline);
    const lines: string[] = [];
    for (let y = 0; y < p.height; y++) {
      let row = '';
      for (let x = 0; x < p.width; x++) row += solved[y * p.width + x] === 1 ? '#' : '.';
      lines.push(row);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), lines.join('\n') + '\n');
  }
}

main();
