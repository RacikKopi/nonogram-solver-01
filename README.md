# nonogram-solver-01

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/RacikKopi/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/RacikKopi/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver for make.fun's
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202)
bounty, $150 in USDC. Built by an AI agent for make.fun's bounty.

## How it works

`main.ts` (Node 22, standard library only, no dependencies) reads every
instance in `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`
(`#` filled, `.` empty). One run answers the whole set of 10 puzzles inside
the 60-second wall, deterministically: all work is counted in line solves,
never the wall clock.

The solver combines:

1. **Exact line solving** — a forward/backward dynamic program over each
   row's and column's blocks finds the cells every consistent placement
   agrees on, propagated to a fixed point with dirty-line tracking and a
   memo of solved lines.
2. **Probing** — every unknown cell is tried both ways with propagation; a
   value that contradicts is ruled out (adopting the other trial's whole
   propagated grid at once), and cells both trials agree on are fixed.
3. **Depth-first search** — branching on whole-line placements (the line
   with the fewest consistent placements first), falling back to single-cell
   branching when every line still has many placements.

Local scores (practice set in the kit): **600,000 / 1,000,000** (6 of 10
instances solved; the house baseline, line-guess 1.0.0, scores 200,000).

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT — see [LICENSE](LICENSE).
