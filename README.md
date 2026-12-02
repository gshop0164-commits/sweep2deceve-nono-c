# DLX Tutup Tepat — Nonogram Solver

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/gshop0164-commits/sweep2deceve-nono-c/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/gshop0164-commits/sweep2deceve-nono-c/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram solver for the [make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202)
"Build the best nonogram solver" (10 puzzles, 60 seconds total).

## Approach: exact cover + Algorithm X

Each row and each column must take exactly one placement of its clue blocks,
and the row placements and column placements must agree on every cell. That
is an exact-cover problem, solved the Algorithm X way:

- **Propagate** — for each line, intersect all of its still-possible
  placements (computed exactly by a block DP over the line, never enumerated)
  and fix every cell that is filled (resp. empty) in all of them. Propagation
  runs on a work queue: a line is re-analysed only when one of its cells
  changed, so a fixpoint pass costs work proportional to the changes.
- **Branch** — when propagation stalls, pick the line with the fewest
  remaining placements (the Algorithm X "shortest column" rule). If it has
  few placements, try each of them in turn; otherwise branch on the most
  balanced unknown cell of that line (fill ratio closest to 50/50, from exact
  forward/backward placement counts), trying the majority value first.

The line DP is iterative and bottom-up (no recursion), runs on flat typed
arrays, and reuses shared scratch tables, so a line analysis costs a few
microseconds. Placement counts come from the same DP (capped); placements
are only enumerated lazily for the chosen branching line, so lines with
astronomic placement counts never need enumeration and the search stays
exact. A per-puzzle wall-clock budget falls back to the best partial grid
found so far, so every puzzle is always answered in the required format.

## Usage

```sh
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

Reads `<input>/<id>/puzzle.txt` for every instance and writes
`<output>/<id>/solution.txt`: one line per row, `#` for filled and `.` for
empty. Node 22+ (TypeScript with erasable syntax only), no dependencies.

## Local grade (practice set)

| Puzzle | Size | Result |
| ------ | ---- | ------ |
| i001 | 22×17 | solved |
| i002 | 23×20 | solved |
| i003 | 30×24 | solved |
| i004 | 26×21 | solved |
| i005 | 44×43 | unsolved (60 s budget) |
| i006 | 49×40 | unsolved |
| i007 | 61×66 | unsolved |
| i008 | 60×67 | unsolved |
| i009 | 65×69 | unsolved |
| i010 | 65×68 | unsolved |

Score on the practice set: **400,000 / 1,000,000** (4/10 puzzles, all 10
answered in format, total runtime ~38 s). The house baseline
(line-guess 1.0.0) scores 200,000 on the same set, so this entry is strictly
above the baseline. The four largest puzzles are planted ~51%-dense random
grids whose clues leave line solving almost nothing to force (after full
propagation only ~18 of 1,892 cells are fixed on i005), so they need search
far beyond the 60-second budget; both exact-cover backtracking and simulated
annealing prototypes were tried on them without a solve inside the budget.

## License

MIT — see [LICENSE](LICENSE).
