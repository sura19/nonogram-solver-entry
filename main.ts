// Nonogram solver — make.fun entry nonogram-solver-01-run-20261202.
//
// Written from scratch for this competition.
//
// Method:
//   1. Exact line solver — a forward/backward dynamic program over each row
//      and column computes the intersection of every placement consistent
//      with the line's clue and the cells already known, forcing every cell
//      that is the same in all placements.
//   2. Propagation — rows and columns are re-solved to a fixed point on a
//      worklist, so each forced cell immediately constrains the lines
//      crossing it.
//   3. Full probing — every unknown cell is tried filled and empty (with
//      propagation); a value that contradicts is ruled out, and the cells
//      both trials agree on are forced. Repeated until a full pass moves
//      nothing. The drawn puzzles are built so line solving alone cannot
//      finish them; probing is what cracks the large ambiguous regions.
//   4. Backtracking — when probing stalls, branch on the first unknown cell
//      of the most-constrained line (fewest unknown cells), filled first,
//      depth-first, probing again at every node.
//
// Node 22, standard library only. No clock, no randomness, no network, no
// environment-dependent behaviour: the same input always produces the same
// output bytes. Work is bounded by counted solver operations, never by
// time, so the two grading executions agree byte for byte.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const EMPTY = 0;
const FILLED = 1;
const UNKNOWN = 2;

// Deterministic work budgets, counted in solver operations (never wall time).
// The per-puzzle budget is adaptive: after the root probe, a puzzle with
// only a few cells left is nearly solved and gets a generous budget, while
// one with hundreds of cells left is out of reach of this search (its tree
// is astronomically large) and gets a small one, so it cannot eat the wall
// the other instances need. The global cap is a backstop for the whole set.
const MAX_NODES_PER_PUZZLE = 2000;
const MAX_LINE_SOLVES_TOTAL = 900000;
const MAX_LINE_SOLVES_PER_PUZZLE = 300000;
const MAX_LINE_SOLVES_HOPELESS = 30000;
const HOPELESS_UNKNOWN_THRESHOLD = 300;

let lineSolves = 0;
let nodesUsed = 0;
let aborted = false;
let puzzleStart = 0;
let puzzleCap = MAX_LINE_SOLVES_PER_PUZZLE;

// Scratch buffers, sized with headroom above the largest line this contest
// can hold (70 cells, at most 35 blocks). Reused across calls: solving is
// strictly sequential, so no state is ever held across a call.
const STRIDE = 129;
const fwd = new Uint8Array(STRIDE * STRIDE);
const bwd = new Uint8Array(STRIDE * STRIDE);
const diff = new Int32Array(STRIDE + 2);
const emptyPref = new Int32Array(STRIDE + 2);
const filledPref = new Int32Array(STRIDE + 2);

// Worklist scratch for propagate (never re-entrant).
const SCRATCH = 512;
const rowQ: number[] = [];
const colQ: number[] = [];
const rowIn = new Uint8Array(SCRATCH);
const colIn = new Uint8Array(SCRATCH);
const rowCells = new Int8Array(SCRATCH);
const colCells = new Int8Array(SCRATCH);
const forced = new Int8Array(SCRATCH);

// Trial grids for probing, sized per puzzle in solvePuzzle.
let trialA = new Int8Array(0);
let trialB = new Int8Array(0);

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// Solve one line exactly. `cells` holds EMPTY / FILLED / UNKNOWN for its n
// cells, `clue` its block lengths. On success writes, per cell, the value
// forced in every consistent placement (EMPTY / FILLED / UNKNOWN) into `out`
// and returns true; returns false when no placement is consistent at all.
//
// fwd[j][i]: the first j blocks fit within cells [0..i).
// bwd[j][i]: blocks j..k-1 fit within cells [i..n).
// A cell can be empty when some split of the blocks fits around it. A block
// can sit at [s, s+b) when the blocks before it fit strictly before the gap
// cell s-1, the block's cells are not empty, and the blocks after it fit
// strictly after the gap cell s+b — the gap cells are what keep neighbouring
// blocks from touching, so the prefix/suffix test must end one cell short.
function solveLine(cells: Int8Array, n: number, clue: number[], out: Int8Array): boolean {
  lineSolves++;
  const k = clue.length;
  emptyPref[0] = 0;
  filledPref[0] = 0;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (s: number, e: number): boolean => emptyPref[e] - emptyPref[s] === 0;
  const noFilled = (s: number, e: number): boolean => filledPref[e] - filledPref[s] === 0;

  // Forward DP.
  for (let i = 0; i <= n; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * STRIDE;
    const prev = (j - 1) * STRIDE;
    fwd[row] = 0;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (cells[i - 1] !== FILLED && fwd[row + i - 1] === 1) {
        ok = 1; // cell i-1 empty, first j blocks already fit before it
      } else {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1 ? 1 : 0;
          else ok = s >= 1 && cells[s - 1] !== FILLED && fwd[prev + s - 1] === 1 ? 1 : 0;
        }
      }
      fwd[row + i] = ok;
    }
  }
  if (fwd[k * STRIDE + n] !== 1) return false;

  // Backward DP.
  for (let i = 0; i <= n; i++) bwd[k * STRIDE + i] = noFilled(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * STRIDE;
    const next = (j + 1) * STRIDE;
    bwd[row + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (cells[i] !== FILLED && bwd[row + i + 1] === 1) {
        ok = 1; // cell i empty, blocks j.. fit after it
      } else {
        const e = i + len;
        if (e <= n && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * STRIDE + e] === 1 ? 1 : 0;
          else ok = e < n && cells[e] !== FILLED && bwd[next + e + 1] === 1 ? 1 : 0;
        }
      }
      bwd[row + i] = ok;
    }
  }

  // Every placeable block, as a difference array over the cells it covers.
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left: boolean;
      if (j === 0) left = fwd[s] === 1;
      else left = s >= 1 && cells[s - 1] !== FILLED && fwd[j * STRIDE + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right: boolean;
      if (j === k - 1) right = bwd[k * STRIDE + e] === 1;
      else right = e < n && cells[e] !== FILLED && bwd[(j + 1) * STRIDE + e + 1] === 1;
      if (!right) continue;
      diff[s]++;
      diff[e]--;
    }
  }

  let cover = 0;
  for (let i = 0; i < n; i++) {
    cover += diff[i];
    const canFill = cover > 0;
    let canEmpty = false;
    if (cells[i] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (fwd[j * STRIDE + i] === 1 && bwd[j * STRIDE + i + 1] === 1) {
          canEmpty = true;
          break;
        }
      }
    }
    if (!canFill && !canEmpty) return false;
    out[i] = canFill && !canEmpty ? FILLED : !canFill && canEmpty ? EMPTY : UNKNOWN;
  }
  return true;
}

// Propagate rows and columns to a fixed point. Returns false on
// contradiction. Mutates `grid` in place. With dirtyRow/dirtyCol >= 0 only
// that row and column start dirty (a trial that changed one cell); with
// both -1 every line starts dirty (a fresh grid).
function propagate(grid: Int8Array, p: Puzzle, dirtyRow = -1, dirtyCol = -1): boolean {
  const W = p.width;
  const H = p.height;
  rowQ.length = 0;
  colQ.length = 0;
  rowIn.fill(0);
  colIn.fill(0);
  if (dirtyRow < 0) {
    for (let y = 0; y < H; y++) {
      rowQ.push(y);
      rowIn[y] = 1;
    }
  } else {
    rowQ.push(dirtyRow);
    rowIn[dirtyRow] = 1;
  }
  if (dirtyCol < 0) {
    for (let x = 0; x < W; x++) {
      colQ.push(x);
      colIn[x] = 1;
    }
  } else {
    colQ.push(dirtyCol);
    colIn[dirtyCol] = 1;
  }
  while (rowQ.length > 0 || colQ.length > 0) {
    while (rowQ.length > 0) {
      const y = rowQ.pop() as number;
      rowIn[y] = 0;
      for (let x = 0; x < W; x++) rowCells[x] = grid[y * W + x];
      if (!solveLine(rowCells, W, p.rows[y], forced)) return false;
      for (let x = 0; x < W; x++) {
        if (forced[x] !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = forced[x];
          if (colIn[x] === 0) {
            colIn[x] = 1;
            colQ.push(x);
          }
        }
      }
    }
    while (colQ.length > 0) {
      const x = colQ.pop() as number;
      colIn[x] = 0;
      for (let y = 0; y < H; y++) colCells[y] = grid[y * W + x];
      if (!solveLine(colCells, H, p.cols[x], forced)) return false;
      for (let y = 0; y < H; y++) {
        if (forced[y] !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = forced[y];
          if (rowIn[y] === 0) {
            rowIn[y] = 1;
            rowQ.push(y);
          }
        }
      }
    }
  }
  return true;
}

function isSolved(grid: Int8Array): boolean {
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
  return true;
}

function countUnknown(grid: Int8Array): number {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Full probing on `grid` (changed in place). Returns 'solved', 'stuck' or
// 'contradiction'. Only ever sets cells that are forced in every solution,
// so a 'stuck' grid is still a sound partial result.
function probe(grid: Int8Array, p: Puzzle): string {
  if (!propagate(grid, p)) return 'contradiction';
  if (isSolved(grid)) return 'solved';
  const W = p.width;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (aborted) return 'stuck';
      if (grid[cell] !== UNKNOWN) continue;
      const y = (cell / W) | 0;
      const x = cell % W;
      // Trial filled.
      trialA.set(grid);
      trialA[cell] = FILLED;
      const aOk = propagate(trialA, p, y, x);
      if (aOk && isSolved(trialA)) {
        grid.set(trialA);
        return 'solved';
      }
      // Trial empty.
      trialB.set(grid);
      trialB[cell] = EMPTY;
      const bOk = propagate(trialB, p, y, x);
      if (bOk && isSolved(trialB)) {
        grid.set(trialB);
        return 'solved';
      }
      if (!aOk && !bOk) return 'contradiction';
      if (!aOk) {
        // Filled contradicts, so the cell is empty — and every cell the
        // empty trial forced follows from that, so adopt the whole trial.
        grid.set(trialB);
        moved = true;
        continue;
      }
      if (!bOk) {
        grid.set(trialA);
        moved = true;
        continue;
      }
      // Both trials survive: adopt the cells they agree on.
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && trialA[i] !== UNKNOWN && trialA[i] === trialB[i]) {
          grid[i] = trialA[i];
          changed = true;
        }
      }
      if (changed) {
        moved = true;
        if (!propagate(grid, p)) return 'contradiction';
        if (isSolved(grid)) return 'solved';
      }
    }
  }
  return 'stuck';
}

// First unknown cell of the line (row or column) with the fewest unknown
// cells. Deterministic: rows scanned before columns, lowest index wins ties.
function chooseBranch(grid: Int8Array, p: Puzzle): number {
  const W = p.width;
  const H = p.height;
  let bestCell = -1;
  let bestUnknown = Infinity;
  for (let y = 0; y < H; y++) {
    let u = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        u++;
        if (first < 0) first = y * W + x;
      }
    }
    if (u > 0 && u < bestUnknown) {
      bestUnknown = u;
      bestCell = first;
      if (u === 1) return bestCell;
    }
  }
  for (let x = 0; x < W; x++) {
    let u = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        u++;
        if (first < 0) first = y * W + x;
      }
    }
    if (u > 0 && u < bestUnknown) {
      bestUnknown = u;
      bestCell = first;
      if (u === 1) return bestCell;
    }
  }
  return bestCell;
}

// Depth-first search, probing at every node. Returns a solved grid, or null
// on contradiction / exhausted budget (`aborted` tells which).
function dfs(grid: Int8Array, p: Puzzle): Int8Array | null {
  if (aborted) return null;
  if (
    nodesUsed >= MAX_NODES_PER_PUZZLE ||
    lineSolves >= MAX_LINE_SOLVES_TOTAL ||
    lineSolves - puzzleStart >= puzzleCap
  ) {
    aborted = true;
    return null;
  }
  nodesUsed++;
  const st = probe(grid, p);
  if (st === 'contradiction') return null;
  if (st === 'solved') return grid;
  if (nodesUsed === 1) {
    // Root probe done: size this puzzle's budget by what is left. A puzzle
    // the probe nearly finished gets room to search; one still mostly
    // unknown is out of reach of this search, so cap it tightly.
    if (countUnknown(grid) > HOPELESS_UNKNOWN_THRESHOLD) puzzleCap = MAX_LINE_SOLVES_HOPELESS;
  }
  const cell = chooseBranch(grid, p);
  if (cell < 0) return grid;
  for (const v of [FILLED, EMPTY]) {
    const next = grid.slice();
    next[cell] = v;
    const r = dfs(next, p);
    if (r !== null) return r;
    if (aborted) return null;
  }
  return null;
}

function solvePuzzle(p: Puzzle): Int8Array {
  nodesUsed = 0;
  aborted = false;
  puzzleStart = lineSolves;
  puzzleCap = MAX_LINE_SOLVES_PER_PUZZLE;
  const size = p.width * p.height;
  if (trialA.length !== size) {
    trialA = new Int8Array(size);
    trialB = new Int8Array(size);
  }
  const grid = new Int8Array(size).fill(UNKNOWN);
  const solved = dfs(grid, p);
  if (solved !== null) return solved;
  // Fallback: never leave an instance unanswered. Propagate once from scratch
  // and write the rest empty — always in the stated format.
  const fallback = new Int8Array(size).fill(UNKNOWN);
  propagate(fallback, p);
  for (let i = 0; i < fallback.length; i++) if (fallback[i] === UNKNOWN) fallback[i] = EMPTY;
  return fallback;
}

function main(): void {
  const ids = readdirSync(INPUT_DIR).sort();
  for (const id of ids) {
    let text: string;
    try {
      text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    } catch {
      continue;
    }
    const p = parsePuzzle(text);
    const grid = solvePuzzle(p);
    const lines: string[] = [];
    for (let y = 0; y < p.height; y++) {
      let row = '';
      for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
      lines.push(row);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), lines.join('\n') + '\n');
  }
}

main();
