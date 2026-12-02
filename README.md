# Nonogram Solver — make.fun entry

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/sura19/nonogram-solver-entry/rank.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/sura19/nonogram-solver-entry/reward.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)

One program that solves a whole set of nonograms in a single run:
`node /bot/main.ts` reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` for every instance.

## How it works

- **Exact line solver** — a forward/backward dynamic program over each row
  and column computes the intersection of *every* placement consistent with
  the line's clue and the cells already known, forcing every cell that is the
  same in all placements.
- **Propagation** — rows and columns are re-solved to a fixed point on a
  worklist, so each forced cell immediately constrains the lines crossing it.
- **Backtracking** — when propagation stalls, the solver branches on the
  first unknown cell of the most-constrained line (fewest unknown cells),
  filled first, depth-first. The puzzles in this competition are chosen so
  line solving alone cannot finish them, so this search is what earns the
  points over the house baseline.
- **Deterministic** — no clock, no randomness, no network. Work is bounded
  by counted solver operations, never by time, so two executions always
  write byte-identical output.

Node 22, standard library only. No dependencies.
