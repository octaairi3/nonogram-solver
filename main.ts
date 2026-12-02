// Nonogram solver: exact line-DP propagation (block-placement counting DP),
// probing with intersection deductions, and depth-first search branching on
// the most confident cell by combined row/column marginals. All budgets are
// counted in line solves, never the clock, so two runs write the same bytes.
// Puzzles are solved in rounds: a first work slice for each, then unsolved
// puzzles share the remaining global budget. An unsolved puzzle is answered
// with its best partial grid (unknown cells empty), which is format-valid.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === F ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function clueOf(cells) {
  const o = [];
  let r = 0;
  for (const c of cells) { if (c === F) r++; else if (r) { o.push(r); r = 0; } }
  if (r) o.push(r);
  return o;
}
const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);

function seedOf(p) {
  let h = 2166136261 >>> 0;
  const mix = (n) => { h ^= n & 0xff; h = Math.imul(h, 16777619); h ^= (n >>> 8) & 0xff; h = Math.imul(h, 16777619); };
  mix(p.width); mix(p.height);
  for (const c of p.rows) { mix(c.length); for (const v of c) mix(v); }
  for (const c of p.cols) { mix(c.length); for (const v of c) mix(v); }
  return h >>> 0;
}
function makeRng(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// Block-placement DP for one line. fwd[j][i] counts placements of blocks
// 0..j-1 within cells [0,i); bwd[j][i] counts placements of blocks j..k-1
// within [i,n). Counts are capped; a cell is forced when every placement
// agrees on it, and its marginal is the filled share of placements.
const CAP = 1e15;
let _f = new Float64Array(0), _b = new Float64Array(0);
function solveLine(line, clue, out, marg) {
  const n = line.length, k = clue.length, W = n + 1, size = (k + 1) * W;
  if (_f.length < size) { _f = new Float64Array(size); _b = new Float64Array(size); }
  const f = _f, b = _b;
  f.fill(0, 0, size); b.fill(0, 0, size);
  const eB = new Int32Array(n + 1), fB = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) { eB[i + 1] = eB[i] + (line[i] === E ? 1 : 0); fB[i + 1] = fB[i] + (line[i] === F ? 1 : 0); }
  const noE = (a, b2) => eB[b2] - eB[a] === 0, noF = (a, b2) => fB[b2] - fB[a] === 0;
  for (let i = 0; i <= n; i++) f[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let ways = 0;
      if (line[i - 1] !== F) ways += f[j * W + i - 1];
      const s = i - len;
      if (s >= 0 && noE(s, i)) {
        if (j === 1) ways += f[s];
        else if (s >= 1 && line[s - 1] !== F) ways += f[(j - 1) * W + s - 1];
      }
      f[j * W + i] = ways > CAP ? CAP : ways;
    }
  }
  if (f[k * W + n] === 0) return false;
  for (let i = 0; i <= n; i++) b[k * W + i] = noF(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let ways = 0;
      if (line[i] !== F) ways += b[j * W + i + 1];
      const e = i + len;
      if (e <= n && noE(i, e)) {
        if (j === k - 1) ways += b[k * W + e];
        else if (e < n && line[e] !== F) ways += b[(j + 1) * W + e + 1];
      }
      b[j * W + i] = ways > CAP ? CAP : ways;
    }
  }
  for (let i = 0; i < n; i++) {
    let filledWays = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const sMin = Math.max(0, i - len + 1), sMax = Math.min(i, n - len);
      for (let s = sMin; s <= sMax; s++) {
        const e = s + len;
        if (!noE(s, e)) continue;
        const before = j === 0 ? (noF(0, s) ? 1 : 0) : ((s >= 1 && line[s - 1] !== F) ? f[j * W + s - 1] : 0);
        if (!before) continue;
        const after = j === k - 1 ? (noF(e, n) ? 1 : 0) : ((e < n && line[e] !== F) ? b[(j + 1) * W + e + 1] : 0);
        filledWays = Math.min(CAP, filledWays + before * after);
      }
    }
    let emptyWays = 0;
    if (line[i] !== F) for (let j = 0; j <= k; j++) emptyWays = Math.min(CAP, emptyWays + f[j * W + i] * b[j * W + i + 1]);
    if (filledWays === 0 && emptyWays === 0) return false;
    out[i] = filledWays > 0 && emptyWays > 0 ? U : filledWays > 0 ? F : E;
    if (marg) marg[i] = filledWays / (filledWays + emptyWays);
  }
  return true;
}

class Solver {
  constructor(p) {
    this.p = p; this.W = p.width; this.H = p.height;
    this.work = 0; this.budget = Infinity;
    this.grid = new Int8Array(this.W * this.H);
    this.trail = [];
    this.rowMarg = []; this.colMarg = [];
    for (let y = 0; y < this.H; y++) this.rowMarg.push(new Float64Array(this.W));
    for (let x = 0; x < this.W; x++) this.colMarg.push(new Float64Array(this.H));
    this.rowDirty = new Uint8Array(this.H).fill(1);
    this.colDirty = new Uint8Array(this.W).fill(1);
    this.rb = new Int8Array(this.W); this.ro = new Int8Array(this.W);
    this.cb = new Int8Array(this.H); this.co = new Int8Array(this.H);
    this.mg = new Float64Array(Math.max(this.W, this.H));
    this.unknowns = this.W * this.H;
  }
  set(cell, v) {
    if (this.grid[cell] === U) {
      this.grid[cell] = v; this.trail.push(cell); this.unknowns--;
      this.rowDirty[(cell / this.W) | 0] = 1; this.colDirty[cell % this.W] = 1;
    }
  }
  undo(mark) {
    while (this.trail.length > mark) {
      const c = this.trail.pop();
      this.grid[c] = U; this.unknowns++;
      this.rowDirty[(c / this.W) | 0] = 1; this.colDirty[c % this.W] = 1;
    }
  }
  propagate() {
    const { W, H, p, grid } = this;
    const qR = new Uint8Array(H), qC = new Uint8Array(W);
    for (let y = 0; y < H; y++) if (this.rowDirty[y]) qR[y] = 1;
    for (let x = 0; x < W; x++) if (this.colDirty[x]) qC[x] = 1;
    for (;;) {
      let any = false;
      for (let y = 0; y < H; y++) {
        if (!qR[y]) continue;
        qR[y] = 0; any = true;
        let unk = 0;
        for (let x = 0; x < W; x++) { this.rb[x] = grid[y * W + x]; if (this.rb[x] === U) unk++; }
        if (!unk) { if (!same(clueOf(this.rb), p.rows[y])) return 'contradiction'; continue; }
        if (++this.work > this.budget) return 'stuck';
        if (!solveLine(this.rb, p.rows[y], this.ro, null)) return 'contradiction';
        for (let x = 0; x < W; x++) if (this.ro[x] !== this.rb[x]) { this.set(y * W + x, this.ro[x]); qC[x] = 1; }
      }
      for (let x = 0; x < W; x++) {
        if (!qC[x]) continue;
        qC[x] = 0; any = true;
        let unk = 0;
        for (let y = 0; y < H; y++) { this.cb[y] = grid[y * W + x]; if (this.cb[y] === U) unk++; }
        if (!unk) { if (!same(clueOf(this.cb), p.cols[x])) return 'contradiction'; continue; }
        if (++this.work > this.budget) return 'stuck';
        if (!solveLine(this.cb, p.cols[x], this.co, null)) return 'contradiction';
        for (let y = 0; y < H; y++) if (this.co[y] !== this.cb[y]) { this.set(y * W + x, this.co[y]); qR[y] = 1; }
      }
      if (!any) break;
    }
    return this.unknowns === 0 ? (this.verify() ? 'solved' : 'contradiction') : 'stuck';
  }
  verify() {
    const { W, H, p, grid } = this;
    for (let y = 0; y < H; y++) if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
    for (let x = 0; x < W; x++) { const c = []; for (let y = 0; y < H; y++) c.push(grid[y * W + x]); if (!same(clueOf(c), p.cols[x])) return false; }
    return true;
  }
  refreshMarginals() {
    const { W, H, p, grid } = this;
    for (let y = 0; y < H; y++) {
      if (!this.rowDirty[y]) continue;
      this.rowDirty[y] = 0;
      for (let x = 0; x < W; x++) this.rb[x] = grid[y * W + x];
      this.work++;
      if (!solveLine(this.rb, p.rows[y], this.ro, this.mg)) return false;
      this.rowMarg[y].set(this.mg.subarray(0, W));
    }
    for (let x = 0; x < W; x++) {
      if (!this.colDirty[x]) continue;
      this.colDirty[x] = 0;
      for (let y = 0; y < H; y++) this.cb[y] = grid[y * W + x];
      this.work++;
      if (!solveLine(this.cb, p.cols[x], this.co, this.mg)) return false;
      this.colMarg[x].set(this.mg.subarray(0, H));
    }
    return true;
  }
  prob(cell) {
    const y = (cell / this.W) | 0, x = cell % this.W;
    const pr = this.rowMarg[y][x], pc = this.colMarg[x][y];
    const num = pr * pc, den = num + (1 - pr) * (1 - pc);
    return den > 0 ? num / den : 0.5;
  }
  // Probing: cells in constrained lines plus the most confident cells are
  // tried both ways; a contradicting value is ruled out and cells both
  // trials agree on are set.
  probe(maxLineU) {
    const { W, H, grid } = this;
    for (let pass = 0; pass < 4; pass++) {
      const rowU = new Int32Array(H), colU = new Int32Array(W);
      for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { rowU[y]++; colU[x]++; }
      const cells = [];
      for (let i = 0; i < grid.length; i++) if (grid[i] === U && (rowU[(i / W) | 0] <= maxLineU || colU[i % W] <= maxLineU)) cells.push(i);
      if (this.refreshMarginals()) {
        const conf = [];
        for (let i = 0; i < grid.length; i++) if (grid[i] === U) conf.push(i);
        conf.sort((a, b2) => Math.abs(this.prob(b2) - 0.5) - Math.abs(this.prob(a) - 0.5));
        const seen = new Set(cells);
        for (const c of conf.slice(0, 120)) if (!seen.has(c)) cells.push(c);
      }
      if (!cells.length) return 'stuck';
      let changed = false;
      for (const cell of cells) {
        if (grid[cell] !== U) continue;
        if (this.work > this.budget) return 'stuck';
        const mark = this.trail.length;
        this.set(cell, F);
        let st = this.propagate();
        if (st === 'solved') return 'solved';
        const mapF = new Map();
        for (let t = mark; t < this.trail.length; t++) mapF.set(this.trail[t], grid[this.trail[t]]);
        const contraF = st === 'contradiction';
        this.undo(mark);
        this.set(cell, E);
        st = this.propagate();
        if (st === 'solved') return 'solved';
        const mapE = new Map();
        for (let t = mark; t < this.trail.length; t++) mapE.set(this.trail[t], grid[this.trail[t]]);
        const contraE = st === 'contradiction';
        this.undo(mark);
        if (contraF && contraE) return 'contradiction';
        if (contraF) { this.set(cell, E); st = this.propagate(); if (st !== 'stuck') return st; changed = true; continue; }
        if (contraE) { this.set(cell, F); st = this.propagate(); if (st !== 'stuck') return st; changed = true; continue; }
        let inter = false;
        for (const [c, v] of mapF) if (mapE.get(c) === v && grid[c] === U) { this.set(c, v); inter = true; }
        if (inter) { st = this.propagate(); if (st !== 'stuck') return st; changed = true; }
      }
      if (!changed) break;
    }
    return 'stuck';
  }
  branchCell(rng) {
    const { W, H, grid } = this;
    if (!this.refreshMarginals()) return null;
    const rowU = new Int32Array(H), colU = new Int32Array(W);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { rowU[y]++; colU[x]++; }
    let best = -1, bestScore = -Infinity, bestProb = 0.5;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== U) continue;
      const y = (i / W) | 0, x = i % W;
      const pr = this.prob(i);
      const score = Math.abs(pr - 0.5) * 1000 - Math.min(rowU[y], colU[x]) + (rng ? rng() * 0.5 : 0);
      if (score > bestScore) { bestScore = score; best = i; bestProb = pr; }
    }
    if (best < 0) return null;
    return { cell: best, first: bestProb >= 0.5 ? F : E };
  }
  dfs(budget, rng) {
    this.budget = this.work + budget;
    const stack = [];
    let st = this.propagate();
    if (st === 'solved') return true;
    if (st === 'contradiction') return false;
    const backtrack = () => {
      while (stack.length) {
        const fr = stack[stack.length - 1];
        this.undo(fr.mark);
        if (!fr.triedSecond) { fr.triedSecond = true; this.set(fr.cell, fr.first === F ? E : F); return true; }
        stack.pop();
      }
      return false;
    };
    while (this.work <= this.budget) {
      st = this.probe(12);
      if (st === 'solved') return true;
      if (st === 'contradiction') {
        if (!backtrack()) return false;
        st = this.propagate();
        if (st === 'solved') return true;
        if (st === 'contradiction' && !backtrack()) return false;
        continue;
      }
      const bc = this.branchCell(rng);
      if (!bc) {
        if (this.unknowns === 0) return this.verify();
        if (!backtrack()) return false;
        st = this.propagate();
        if (st === 'solved') return true;
        continue;
      }
      const mark = this.trail.length;
      stack.push({ cell: bc.cell, first: bc.first, triedSecond: false, mark });
      this.set(bc.cell, bc.first);
      st = this.propagate();
      if (st === 'solved') return true;
      if (st === 'contradiction') {
        if (!backtrack()) return false;
        st = this.propagate();
        if (st === 'solved') return true;
      }
    }
    return false;
  }
}

function solvePuzzle(p, budget) {
  const solver = new Solver(p);
  const rng = makeRng(seedOf(p));
  const ok = solver.dfs(budget, rng);
  return { grid: solver.grid.slice(), solved: ok && solver.verify(), work: solver.work };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const GLOBAL_WORK = 850000;
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
const results = new Map();
let spent = 0;
for (const { id, p } of puzzles) {
  const cells = p.width * p.height;
  const slice = cells < 1000 ? 40000 : cells < 2500 ? 340000 : 120000;
  const r = solvePuzzle(p, Math.min(slice, GLOBAL_WORK - spent));
  spent += r.work;
  results.set(id, r);
}
for (let round = 0; round < 3 && spent < GLOBAL_WORK; round++) {
  const unsolved = puzzles.filter(({ id }) => !results.get(id).solved);
  if (!unsolved.length) break;
  const share = Math.floor((GLOBAL_WORK - spent) / unsolved.length);
  if (share < 5000) break;
  for (const { id, p } of unsolved) {
    if (spent >= GLOBAL_WORK) break;
    const r = solvePuzzle(p, Math.min(share, GLOBAL_WORK - spent));
    spent += r.work;
    if (r.solved) results.set(id, r);
  }
}
for (const { id, p } of puzzles) {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, results.get(id).grid));
}
