// Nonogram solver for make.fun's nonogram-solver-01.
//
// Approach (all deterministic, work counted in line solves, never the clock):
//   1. Exact line solving: for every row/column, a forward/backward DP over the
//      clue's blocks finds the cells every consistent placement agrees on.
//   2. Propagation to a fixed point, with dirty-line tracking.
//   3. Probing: every unknown cell is tried both ways with propagation; a value
//      that contradicts is ruled out, cells both trials agree on are fixed.
//   4. Depth-first search, branching on whole-line placements: at each node the
//      line with the fewest consistent placements is chosen (ties broken by
//      fixed order), and each of its placements is tried in turn. When every
//      line still has many placements, fall back to branching on a single cell.
// Any grid that satisfies every clue scores full points, so the search stops at
// the first complete solution. If the work budget runs out, the best partial
// grid is still written out in the stated format (unknown cells as '.').
//
// Run: node /bot/main.ts  (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override
// the directories for local runs).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Total line solves allowed for the whole set of 10 instances. A line solve is
// a small DP pass (tens of microseconds), so this is far inside the 60 s wall
// on the practice set and on freshly drawn sets (see the tuning notes in
// README.md), while keeping the run deterministic: the same work always gives
// the same answers, on any machine.
const TOTAL_WORK = 2500000;
// At most this many placements are counted when choosing a branch line.
const BRANCH_CAP = 8;

class Work {
  constructor(limit, used = 0) {
    this.used = used;
    this.limit = limit;
  }
  get left() {
    return this.limit - this.used;
  }
  get out() {
    return this.used >= this.limit;
  }
}

// ---------------------------------------------------------------------------
// Exact line solver
//
// solveLine(line, clue, out, scratch) -> true when at least one placement of
// the blocks fits the line's known cells; out[i] is the value every fitting
// placement agrees on (UNKNOWN when they disagree). false on contradiction.
//
// The DP: fwd[j][i] = blocks 0..j-1 fit in line[0..i); bwd[j][i] = blocks
// j..k-1 fit in line[i..L). A cell may be empty when some split j has
// fwd[j][c] and bwd[j][c+1]; a cell may be filled when it lies inside some
// block placement whose left and right sides both fit.
// ---------------------------------------------------------------------------
class LineSolver {
  constructor(maxLen, maxBlocks) {
    this.maxLen = maxLen;
    this.maxBlocks = maxBlocks;
    this.fwd = new Uint8Array((maxBlocks + 1) * (maxLen + 1));
    this.bwd = new Uint8Array((maxBlocks + 1) * (maxLen + 1));
    this.empPref = new Int32Array(maxLen + 1);
    this.filPref = new Int32Array(maxLen + 1);
    this.fillMark = new Int32Array(maxLen + 1);
    this.canEmpty = new Uint8Array(maxLen);
    // Memo of solved lines: solveLine is a pure function of a line's content
    // (and its clue, fixed per line id), and probing re-solves the same lines
    // with the same contents thousands of times. A hit returns the forced
    // cells without the DP. Key: "<line id>:<content>"; value: the forced
    // cells as a string, or null for a contradiction. The cache only affects
    // speed, never results, so clearing it at a fixed size keeps the run
    // deterministic.
    this.memo = new Map();
    this.memoLimit = 200000;
  }

  solve(line, clue, out, id = -1) {
    const L = line.length;
    const k = clue.length;
    let memoKey = null;
    if (id >= 0) {
      memoKey = id + ':' + line.join('');
      const hit = this.memo.get(memoKey);
      if (hit !== undefined) {
        if (hit === null) return false;
        for (let i = 0; i < L; i++) out[i] = hit.charCodeAt(i) - 48;
        return true;
      }
    }
    const { fwd, bwd, empPref, filPref, fillMark, canEmpty } = this;
    empPref[0] = 0;
    filPref[0] = 0;
    for (let i = 0; i < L; i++) {
      empPref[i + 1] = empPref[i] + (line[i] === EMPTY ? 1 : 0);
      filPref[i + 1] = filPref[i] + (line[i] === FILLED ? 1 : 0);
    }
    // Range checks are inlined (empPref[b] - empPref[a] === 0 means no EMPTY
    // in [a, b); filPref likewise for FILLED): the DP's inner loops run hot
    // and a closure call per cell costs more than the check itself.
    const W = L + 1;
    // Only the borders need clearing: fwd[j][0] (j >= 1) and bwd[j][L]
    // (j < k) are never written by the recurrences, so a whole-table fill
    // would be wasted work on every call.
    for (let i = 0; i <= L; i++) fwd[i] = filPref[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) fwd[j * W] = 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W;
      const prev = (j - 1) * W;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        if (!ok) {
          const s = i - len;
          if (s >= 0 && empPref[i] - empPref[s] === 0) {
            if (j === 1) ok = fwd[s] === 1;
            else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
          }
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W + L] !== 1) {
      if (memoKey !== null) this.memoSet(memoKey, null);
      return false;
    }
    const filL = filPref[L];
    for (let i = 0; i <= L; i++) bwd[k * W + i] = filL - filPref[i] === 0 ? 1 : 0;
    for (let j = 0; j < k; j++) bwd[j * W + L] = 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W;
      const next = (j + 1) * W;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        if (!ok) {
          const e = i + len;
          if (e <= L && empPref[e] - empPref[i] === 0) {
            if (j === k - 1) ok = bwd[k * W + e] === 1;
            else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
          }
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    canEmpty.fill(0, 0, L);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    fillMark.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (empPref[s + len] - empPref[s] !== 0) continue;
        const left =
          j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? bwd[k * W + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (line[c] !== UNKNOWN) {
        out[c] = line[c];
        continue;
      }
      if (!f && !e) {
        if (memoKey !== null) this.memoSet(memoKey, null);
        return false;
      }
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    if (memoKey !== null) this.memoSet(memoKey, out.join(''));
    return true;
  }

  memoSet(key, value) {
    if (this.memo.size >= this.memoLimit) this.memo.clear();
    this.memo.set(key, value);
  }
}

// ---------------------------------------------------------------------------
// Puzzle + propagation
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

class Solver {
  constructor(puzzle, work) {
    this.p = puzzle;
    this.work = work;
    const { width: W, height: H } = puzzle;
    this.W = W;
    this.H = H;
    let maxBlocks = 0;
    for (const c of puzzle.rows) maxBlocks = Math.max(maxBlocks, c.length);
    for (const c of puzzle.cols) maxBlocks = Math.max(maxBlocks, c.length);
    this.ls = new LineSolver(Math.max(W, H), maxBlocks);
    this.rowBuf = new Int8Array(W);
    this.rowOut = new Int8Array(W);
    this.colBuf = new Int8Array(H);
    this.colOut = new Int8Array(H);
    this.rowDirty = new Uint8Array(H);
    this.colDirty = new Uint8Array(W);
    this.dr = new Uint8Array(H);
    this.dc = new Uint8Array(W);
    // Cells a propagate call sets, for probing's agreement scan: changed
    // cells are few, so scanning only them beats scanning the whole grid.
    this.chg = new Int32Array(W * H);
    this.chgStamp = new Int32Array(W * H);
    this.chgId = 0;
    this.chgN = 0;
    this.seen = new Int32Array(W * H);
    this.seenId = 0;
  }

  markChanged(cell) {
    if (this.chgStamp[cell] !== this.chgId) {
      this.chgStamp[cell] = this.chgId;
      this.chg[this.chgN++] = cell;
    }
  }

  // Propagate line solving to a fixed point on grid (changed in place).
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  propagate(grid, dirtyRows, dirtyCols) {
    const { p, W, H, ls, work } = this;
    const rd = dirtyRows ?? this.rowDirty.fill(1);
    const cd = dirtyCols ?? this.colDirty.fill(1);
    this.chgId++;
    this.chgN = 0;
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rd[y]) continue;
        rd[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x];
          if (this.rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++work.used > work.limit) return 'budget';
        if (!ls.solve(this.rowBuf, p.rows[y], this.rowOut, y)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            this.markChanged(y * W + x);
            cd[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!cd[x]) continue;
        cd[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (this.colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++work.used > work.limit) return 'budget';
        if (!ls.solve(this.colBuf, p.cols[x], this.colOut, H + x)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            this.markChanged(y * W + x);
            rd[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid) {
    const { p, W, H } = this;
    const clueOf = (cells) => {
      const out = [];
      let run = 0;
      for (const c of cells) {
        if (c === FILLED) run++;
        else if (run > 0) {
          out.push(run);
          run = 0;
        }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++)
      if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
    for (let x = 0; x < W; x++) {
      const col = [];
      for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
      if (!same(clueOf(col), p.cols[x])) return false;
    }
    return true;
  }

  // Try setting cell to value on a copy and propagate. Returns the propagated
  // copy, its status, and the cells the trial changed (a snapshot).
  trial(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const { W, H } = this;
    const dr = this.dr.fill(0);
    const dc = this.dc.fill(0);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const status = this.propagate(g, dr, dc);
    return { grid: g, status, changed: this.chg.slice(0, this.chgN) };
  }

  // Probing: for each unknown cell, try both values; rule out a contradicting
  // one, keep what both trials agree on. Repeats until a full pass moves
  // nothing. Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  //
  // Two rules keep this cheap. First, when one trial contradicts, the other
  // trial's whole propagated grid is adopted at once: every cell it set
  // follows from the value now proven, and it is already propagated to a
  // fixed point, so no re-propagation is owed. Second, the grid is kept
  // fully propagated at all times, so after agreement cells are set only
  // their rows and columns are re-solved, never the whole grid.
  probe(grid) {
    let status = this.propagate(grid);
    if (status !== 'stuck') return status;
    for (let moved = true; moved; ) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work.out) return 'budget';
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        if (this.work.out) return 'budget';
        const b = this.trial(grid, cell, EMPTY);
        if (b.status === 'solved') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
        } else {
          // What both trials agree on, over the cells either trial changed
          // (a small set), not the whole grid; then re-solve only the rows
          // and columns those cells touch.
          let changed = false;
          this.seenId++;
          const seen = this.seen;
          const sid = this.seenId;
          const dr = this.dr.fill(0);
          const dc = this.dc.fill(0);
          for (const lst of [a.changed, b.changed]) {
            for (let t = 0; t < lst.length; t++) {
              const i = lst[t];
              if (seen[i] === sid) continue;
              seen[i] = sid;
              if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
                grid[i] = a.grid[i];
                dr[(i / this.W) | 0] = 1;
                dc[i % this.W] = 1;
                changed = true;
              }
            }
          }
          if (changed) {
            moved = true;
            status = this.propagate(grid, dr, dc);
            if (status !== 'stuck') return status;
          }
        }
      }
    }
    return 'stuck';
  }

  // Count (up to cap) the placements of a line's blocks consistent with its
  // known cells, and optionally collect them as full-line assignments.
  // A placement is an Int8Array of the line's cells (FILLED/EMPTY only).
  countPlacements(line, clue, cap, collect) {
    const L = line.length;
    const k = clue.length;
    const suffix = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) suffix[j] = suffix[j + 1] + clue[j] + 1;
    let count = 0;
    const assign = new Int8Array(L).fill(EMPTY);
    const rec = (j, pos) => {
      if (count >= cap) return;
      if (j === k) {
        // Everything past the last block must be empty: no FILLED may remain.
        for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
        count++;
        if (collect) collect.push(assign.slice());
        return;
      }
      const len = clue[j];
      const last = L - suffix[j] + 1;
      for (let s = pos; s <= last; s++) {
        if (count >= cap) return;
        if (s > 0 && line[s - 1] === FILLED) break; // a filled cell blocks the gap
        let ok = true;
        for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
        if (!ok) {
          // An EMPTY cell inside the block: a later start may still work only
          // if this start's range is not forced past it; keep scanning.
          if (line[s] === FILLED) break;
          continue;
        }
        // The cell right after the block (whether or not another block
        // follows) must be empty-able: it belongs to no block.
        if (s + len < L && line[s + len] === FILLED) continue;
        for (let i = s; i < s + len; i++) assign[i] = FILLED;
        rec(j + 1, s + len + 1);
        for (let i = s; i < s + len; i++) assign[i] = EMPTY;
        if (line[s] === FILLED) break; // this filled cell must be inside block j
      }
    };
    rec(0, 0);
    return count;
  }

  // The line (row or column) with the fewest consistent placements, and its
  // placement count. Counts are capped at BRANCH_CAP + 1: a count of
  // BRANCH_CAP + 1 means "more than BRANCH_CAP", never an exact count, so a
  // capped count can never be mistaken for a small exact one.
  pickBranchLine(grid) {
    const { p, W, H } = this;
    let best = null;
    let bestCount = Infinity;
    let bestUnknown = -1;
    for (let y = 0; y < H; y++) {
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        this.rowBuf[x] = grid[y * W + x];
        if (this.rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      const c = this.countPlacements(this.rowBuf, p.rows[y], BRANCH_CAP + 1, null);
      if (c < bestCount || (c === bestCount && unknown > bestUnknown)) {
        bestCount = c;
        bestUnknown = unknown;
        best = { isRow: true, index: y };
        if (c <= 2) return { line: best, count: c };
      }
    }
    for (let x = 0; x < W; x++) {
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        this.colBuf[y] = grid[y * W + x];
        if (this.colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      const c = this.countPlacements(this.colBuf, p.cols[x], BRANCH_CAP + 1, null);
      if (c < bestCount || (c === bestCount && unknown > bestUnknown)) {
        bestCount = c;
        bestUnknown = unknown;
        best = { isRow: false, index: x };
        if (c <= 2) return { line: best, count: c };
      }
    }
    return { line: best, count: bestCount };
  }

  // Depth-first search from a propagated-but-stuck grid. Returns a solved
  // grid, or null when the tree is exhausted or the work budget runs out.
  dfs(grid) {
    const status = this.propagate(grid);
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null;
    if (this.work.out) return null;
    const { line, count } = this.pickBranchLine(grid);
    if (!line) return null;
    const { W, H, p } = this;
    if (count > BRANCH_CAP) {
      // No line is narrow enough to branch on whole: branch on one cell of
      // the line with the fewest unknown cells.
      let cell = -1;
      let bestN = Infinity;
      const scan = (isRow, idx) => {
        let n = 0;
        let first = -1;
        const len = isRow ? W : H;
        for (let i = 0; i < len; i++) {
          const c = isRow ? idx * W + i : i * W + idx;
          if (grid[c] === UNKNOWN) {
            n++;
            if (first < 0) first = c;
          }
        }
        if (n > 0 && n < bestN) {
          bestN = n;
          cell = first;
        }
      };
      for (let y = 0; y < H; y++) scan(true, y);
      for (let x = 0; x < W; x++) scan(false, x);
      if (cell < 0) return null;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const r = this.dfs(g);
        if (r) return r;
        if (this.work.out) return null;
      }
      return null;
    }
    // Enumerate the chosen line's placements and try each in turn.
    const placements = [];
    if (line.isRow) {
      for (let x = 0; x < W; x++) this.rowBuf[x] = grid[line.index * W + x];
      this.countPlacements(this.rowBuf, p.rows[line.index], Infinity, placements);
      for (const pl of placements) {
        const g = grid.slice();
        for (let x = 0; x < W; x++) g[line.index * W + x] = pl[x];
        const r = this.dfs(g);
        if (r) return r;
        if (this.work.out) return null;
      }
    } else {
      for (let y = 0; y < H; y++) this.colBuf[y] = grid[y * W + line.index];
      this.countPlacements(this.colBuf, p.cols[line.index], Infinity, placements);
      for (const pl of placements) {
        const g = grid.slice();
        for (let y = 0; y < H; y++) g[y * W + line.index] = pl[y];
        const r = this.dfs(g);
        if (r) return r;
        if (this.work.out) return null;
      }
    }
    return null;
  }

  // Solve one puzzle. Returns the grid to write out (FILLED/EMPTY/UNKNOWN;
  // UNKNOWN cells are written as '.').
  solve() {
    const { W, H } = this;
    const grid = new Int8Array(W * H);
    let status = this.propagate(grid);
    if (status === 'solved') return grid;
    if (status === 'stuck') status = this.probe(grid);
    if (status === 'solved') return grid;
    if (status === 'stuck') {
      const found = this.dfs(grid);
      if (found) return found;
    }
    return grid;
  }
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++)
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const puzzles = ids.map((id) => ({
    id,
    puzzle: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
  }));
  const totalCells = puzzles.reduce((s, e) => s + e.puzzle.width * e.puzzle.height, 0);
  const work = new Work(TOTAL_WORK);
  for (const { id, puzzle } of puzzles) {
    // A fair share of the remaining budget, by cell count, with a floor so a
    // small puzzle is never starved by rounding.
    const share = Math.max(
      20000,
      Math.floor((work.left * puzzle.width * puzzle.height) / Math.max(1, totalCells)),
    );
    const sub = new Work(work.used + share, work.used);
    const solver = new Solver(puzzle, sub);
    const grid = solver.solve();
    work.used = sub.used;
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
  }
}

main();
