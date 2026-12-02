// Nonogram solver: loopy belief propagation over row/column automaton
// factors, batch decimation of the most polarized cells with exact
// line-DP propagation after every batch, and a probing DFS finish
// whose branching cell is chosen by probe deduction counts.
// All budgets are counted in work units (line solves and BP sweeps),
// never the clock, and every random choice comes from a generator
// seeded by the puzzle itself, so two runs write the same bytes.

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

function gridText(p, grid, belief) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) {
      const c = grid[y * p.width + x];
      row += c === F || (c === U && belief && belief[y * p.width + x] >= 0.5) ? '#' : '.';
    }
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

// One line (a row or a column) as a finite automaton over
// (block index, current run length). The same transitions drive the
// exact boolean line solve and the BP factor messages.
class LineInfo {
  constructor(clue, n) {
    this.clue = clue; this.n = n; this.m = clue.length;
    const maxR = this.m ? Math.max(...clue) : 0;
    this.W = maxR + 1; this.S = (this.m + 1) * this.W;
    this.tF = new Int16Array(this.S).fill(-1);
    this.tE = new Int16Array(this.S).fill(-1);
    this.acc = new Uint8Array(this.S);
    for (let k = 0; k <= this.m; k++) for (let r = 0; r <= maxR; r++) {
      const s = k * this.W + r;
      if (k < this.m && r < clue[k]) this.tF[s] = k * this.W + r + 1;
      if (r === 0) this.tE[s] = k * this.W;
      else if (k < this.m && r === clue[k]) this.tE[s] = (k + 1) * this.W;
      if ((k === this.m && r === 0) || (this.m > 0 && k === this.m - 1 && r === clue[k])) this.acc[s] = 1;
    }
    this.fwd = new Uint8Array((n + 1) * this.S);
    this.bwd = new Uint8Array((n + 1) * this.S);
    this.out = new Int8Array(n);
    this.line = new Int8Array(n);
    this.cache = new Map();
    this.actList = []; for (let i = 0; i <= n; i++) this.actList.push(new Int32Array(this.S));
    this.actLen = new Int32Array(n + 1);
    this.ff = new Float64Array((n + 1) * this.S);
    this.fb = new Float64Array((n + 1) * this.S);
    this.wF = new Float64Array(n); this.wE = new Float64Array(n);
    this.mF = new Float64Array(n).fill(0.5); this.mE = new Float64Array(n).fill(0.5);
  }
  // Exact line solve: fills this.out with forced cells; false on contradiction.
  solve(solver) {
    const { n, line } = this;
    let h = 2166136261 >>> 0;
    for (let i = 0; i < n; i++) { h ^= line[i] + 1; h = Math.imul(h, 16777619); }
    const hit = this.cache.get(h);
    if (hit) {
      let eq = true;
      for (let i = 0; i < n; i++) if (hit.inp[i] !== line[i]) { eq = false; break; }
      if (eq) { solver.work += n * 4; this.out.set(hit.out); return hit.ok; }
    }
    solver.work += n * this.S;
    const { S, tF, tE, acc, fwd, bwd, out, actList, actLen } = this;
    fwd.fill(0); bwd.fill(0); fwd[0] = 1;
    actList[0][0] = 0; actLen[0] = 1;
    for (let i = 0; i < n; i++) {
      const fo = i * S, go = (i + 1) * S, li = line[i];
      let nl = 0;
      for (let a = 0; a < actLen[i]; a++) {
        const st = actList[i][a]; if (!fwd[fo + st]) continue;
        if (li !== E) { const t = tF[st]; if (t >= 0 && !fwd[go + t]) { fwd[go + t] = 1; actList[i + 1][nl++] = t; } }
        if (li !== F) { const t = tE[st]; if (t >= 0 && !fwd[go + t]) { fwd[go + t] = 1; actList[i + 1][nl++] = t; } }
      }
      actLen[i + 1] = nl;
      if (!nl) { this.cache.set(h, { inp: line.slice(), out: out.slice(), ok: false }); return false; }
    }
    let any = false;
    for (let a = 0; a < actLen[n]; a++) { const st = actList[n][a]; if (acc[st]) { bwd[n * S + st] = 1; any = true; } }
    if (!any) { this.cache.set(h, { inp: line.slice(), out: out.slice(), ok: false }); return false; }
    for (let i = n - 1; i >= 0; i--) {
      const bo = i * S, go = (i + 1) * S, li = line[i];
      for (let a = 0; a < actLen[i]; a++) {
        const st = actList[i][a]; if (!fwd[bo + st]) continue;
        let ok = 0;
        if (li !== E) { const t = tF[st]; if (t >= 0 && bwd[go + t]) ok = 1; }
        if (!ok && li !== F) { const t = tE[st]; if (t >= 0 && bwd[go + t]) ok = 1; }
        bwd[bo + st] = ok;
      }
    }
    for (let i = 0; i < n; i++) {
      const fo = i * S, go = (i + 1) * S, li = line[i];
      let canF = 0, canE = 0;
      for (let a = 0; a < actLen[i]; a++) {
        const st = actList[i][a]; if (!fwd[fo + st] || !bwd[fo + st]) continue;
        if (li !== E) { const t = tF[st]; if (t >= 0 && bwd[go + t]) canF = 1; }
        if (li !== F) { const t = tE[st]; if (t >= 0 && bwd[go + t]) canE = 1; }
        if (canF && canE) break;
      }
      out[i] = canF && canE ? U : canF ? F : E;
    }
    if (this.cache.size > 4000) this.cache.clear();
    this.cache.set(h, { inp: line.slice(), out: out.slice(), ok: true });
    return true;
  }
  // BP factor-to-cell messages from the incoming weights wF/wE.
  // Only automaton states reachable under the weights are visited.
  computeMessages(solver) {
    const { n, S, tF, tE, acc, ff, fb, wF, wE, mF, mE } = this;
    if (!this.bpAct) { this.bpAct = []; for (let i = 0; i <= n; i++) this.bpAct.push(new Int32Array(S)); this.bpLen = new Int32Array(n + 1); }
    const act = this.bpAct, actLen = this.bpLen;
    ff.fill(0); fb.fill(0); ff[0] = 1;
    act[0][0] = 0; actLen[0] = 1;
    let visits = 0;
    for (let i = 0; i < n; i++) {
      const fo = i * S, go = (i + 1) * S, wf = wF[i], we = wE[i];
      let nl = 0, mx = 0;
      for (let a = 0; a < actLen[i]; a++) {
        const st = act[i][a]; const c = ff[fo + st]; if (!c) continue;
        visits++;
        const tf = tF[st]; if (tf >= 0 && wf > 0) { if (!ff[go + tf]) act[i + 1][nl++] = tf; ff[go + tf] += c * wf; }
        const te = tE[st]; if (te >= 0 && we > 0) { if (!ff[go + te]) act[i + 1][nl++] = te; ff[go + te] += c * we; }
      }
      actLen[i + 1] = nl;
      for (let a = 0; a < nl; a++) { const v = ff[go + act[i + 1][a]]; if (v > mx) mx = v; }
      if (mx > 0) for (let a = 0; a < nl; a++) ff[go + act[i + 1][a]] /= mx;
    }
    for (let a = 0; a < actLen[n]; a++) { const st = act[n][a]; if (acc[st]) fb[n * S + st] = 1; }
    for (let i = n - 1; i >= 0; i--) {
      const bo = i * S, go = (i + 1) * S, wf = wF[i], we = wE[i];
      let mx = 0;
      for (let a = 0; a < actLen[i]; a++) {
        const st = act[i][a]; let tot = 0; visits++;
        const tf = tF[st]; if (tf >= 0) tot += wf * fb[go + tf];
        const te = tE[st]; if (te >= 0) tot += we * fb[go + te];
        fb[bo + st] = tot; if (tot > mx) mx = tot;
      }
      if (mx > 0) for (let a = 0; a < actLen[i]; a++) fb[bo + act[i][a]] /= mx;
    }
    for (let i = 0; i < n; i++) {
      const fo = i * S, go = (i + 1) * S;
      let sf = 0, se = 0;
      for (let a = 0; a < actLen[i]; a++) {
        const st = act[i][a]; const c = ff[fo + st]; if (!c) continue;
        const tf = tF[st]; if (tf >= 0) sf += c * fb[go + tf];
        const te = tE[st]; if (te >= 0) se += c * fb[go + te];
      }
      const tot = sf + se;
      if (tot > 0) { mF[i] = sf / tot; mE[i] = se / tot; } else { mF[i] = 0.5; mE[i] = 0.5; }
    }
    solver.work += visits * 2;
  }
}

class Solver {
  constructor(p) {
    this.p = p; this.W = p.width; this.H = p.height;
    this.grid = new Int8Array(this.W * this.H);
    this.trail = []; this.unknowns = this.W * this.H;
    this.rows = p.rows.map((c) => new LineInfo(c, this.W));
    this.cols = p.cols.map((c) => new LineInfo(c, this.H));
    this.qR = new Uint8Array(this.H).fill(1); this.qC = new Uint8Array(this.W).fill(1);
    this.belief = new Float64Array(this.W * this.H).fill(0.5);
    this.field = new Float64Array(this.W * this.H);
    this.work = 0; this.nodes = 0;
    this.decimFixed = new Map();
    this.batches = [];
    this.dfsConflicts = new Set();
    this.trackConflicts = false;
  }
  set(cell, v) {
    if (this.grid[cell] === U) {
      this.grid[cell] = v; this.trail.push(cell); this.unknowns--;
      this.qR[(cell / this.W) | 0] = 1; this.qC[cell % this.W] = 1;
    }
  }
  undo(mark) {
    while (this.trail.length > mark) {
      const c = this.trail.pop();
      this.grid[c] = U; this.unknowns++;
      this.qR[(c / this.W) | 0] = 1; this.qC[c % this.W] = 1;
    }
  }
  loadRow(y) { const L = this.rows[y]; for (let x = 0; x < this.W; x++) L.line[x] = this.grid[y * this.W + x]; return L; }
  loadCol(x) { const L = this.cols[x]; for (let y = 0; y < this.H; y++) L.line[y] = this.grid[y * this.W + x]; return L; }
  noteConflict(isRow, idx) {
    this.conflict = { isRow, idx };
    if (!this.trackConflicts) return;
    if (isRow) { for (let x = 0; x < this.W; x++) { const c = idx * this.W + x; if (this.decimFixed.has(c)) this.dfsConflicts.add(c); } }
    else { for (let y = 0; y < this.H; y++) { const c = y * this.W + idx; if (this.decimFixed.has(c)) this.dfsConflicts.add(c); } }
  }
  propagate() {
    const { W, H } = this;
    const qR = this.qR, qC = this.qC;
    for (;;) {
      let any = false;
      for (let y = 0; y < H; y++) {
        if (!qR[y]) continue;
        qR[y] = 0; any = true;
        const L = this.loadRow(y);
        let unk = 0; for (let x = 0; x < W; x++) if (L.line[x] === U) unk++;
        if (!unk) { if (!same(clueOf(L.line), this.p.rows[y])) { this.noteConflict(true, y); return 'contradiction'; } continue; }
        if (!L.solve(this)) { this.noteConflict(true, y); return 'contradiction'; }
        for (let x = 0; x < W; x++) if (L.out[x] !== L.line[x]) this.set(y * W + x, L.out[x]);
      }
      for (let x = 0; x < W; x++) {
        if (!qC[x]) continue;
        qC[x] = 0; any = true;
        const L = this.loadCol(x);
        let unk = 0; for (let y = 0; y < H; y++) if (L.line[y] === U) unk++;
        if (!unk) { if (!same(clueOf(L.line), this.p.cols[x])) { this.noteConflict(false, x); return 'contradiction'; } continue; }
        if (!L.solve(this)) { this.noteConflict(false, x); return 'contradiction'; }
        for (let y = 0; y < H; y++) if (L.out[y] !== L.line[y]) this.set(y * W + x, L.out[y]);
      }
      if (!any) break;
    }
    return this.unknowns === 0 ? (this.verify() ? 'solved' : 'contradiction') : 'stuck';
  }
  // Release decimation fixes (keep the rest), then re-derive by propagation.
  releaseFixes(release) {
    this.batches = [];
    this.dfsConflicts = new Set();
    this.trackConflicts = false;
    const keep = [];
    for (const c of this.decimFixed.keys()) if (!release.has(c) && this.grid[c] !== U) keep.push([c, this.grid[c]]);
    for (const c of release) this.decimFixed.delete(c);
    this.undo(0);
    for (const [c, v] of keep) this.set(c, v);
    if (keep.length) this.batches.push(keep.map(([c, v]) => [c, v]));
    return this.propagate();
  }
  // The current fixes contradict along this.conflict: release the least
  // polarized decimation fix on that line, one at a time, until the
  // grid is consistent again. Returns the propagation status.
  repairConflict(maxReleases) {
    for (let r = 0; r < maxReleases; r++) {
      const cf = this.conflict;
      if (!cf) return 'stuck';
      const suspects = [];
      if (cf.isRow) { for (let x = 0; x < this.W; x++) { const c = cf.idx * this.W + x; if (this.decimFixed.has(c)) suspects.push(c); } }
      else { for (let y = 0; y < this.H; y++) { const c = y * this.W + cf.idx; if (this.decimFixed.has(c)) suspects.push(c); } }
      if (!suspects.length) return 'contradiction';
      suspects.sort((a, b) => this.decimFixed.get(a) - this.decimFixed.get(b));
      const st = this.releaseFixes(new Set([suspects[0]]));
      if (st !== 'contradiction') return st;
    }
    return 'contradiction';
  }
  // Rebuild the grid from the first k recorded batches and propagate.
  rebuildBatches(k) {
    this.undo(0);
    this.decimFixed.clear();
    for (let b = 0; b < k; b++) for (const [c, v] of this.batches[b]) {
      this.set(c, v);
      this.decimFixed.set(c, Math.abs(this.belief[c] - 0.5));
    }
    return this.propagate();
  }
  // The recorded batches contradict somewhere: bisect for the first
  // contradicting batch prefix, drop that batch, flip its least
  // polarized cell, and keep the consistent prefix. Repeats until
  // consistent or rounds run out.
  bisectRepair(maxRounds) {
    for (let round = 0; round < maxRounds; round++) {
      let st = this.rebuildBatches(this.batches.length);
      if (st === 'solved') return st;
      if (st !== 'contradiction') return st;
      let lo = 0, hi = this.batches.length;
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        st = this.rebuildBatches(mid + 1);
        if (st === 'contradiction') hi = mid; else lo = mid + 1;
      }
      const bad = this.batches[lo];
      this.batches = this.batches.slice(0, lo);
      st = this.rebuildBatches(lo);
      if (st === 'solved') return st;
      if (st === 'contradiction') continue;
      if (bad && bad.length) {
        let flipCell = bad[0][0], flipPol = Infinity, flipVal = bad[0][1];
        for (const [c, v] of bad) { const pol = Math.abs(this.belief[c] - 0.5); if (pol < flipPol) { flipPol = pol; flipCell = c; flipVal = v; } }
        if (this.grid[flipCell] === U) {
          this.set(flipCell, flipVal === F ? E : F);
          this.decimFixed.set(flipCell, flipPol);
          this.batches.push([[flipCell, flipVal === F ? E : F]]);
          st = this.propagate();
          if (st === 'solved') return st;
          if (st === 'contradiction') continue;
        }
      }
      return 'stuck';
    }
    return 'contradiction';
  }
  verify() {
    const { W, H, p, grid } = this;
    for (let y = 0; y < H; y++) if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
    for (let x = 0; x < W; x++) { const c = []; for (let y = 0; y < H; y++) c.push(grid[y * W + x]); if (!same(clueOf(c), p.cols[x])) return false; }
    return true;
  }
  runBP(iters, damping, reinforce = 0) {
    const { W, H, rows, cols, grid } = this;
    for (let it = 0; it < iters; it++) {
      for (let y = 0; y < H; y++) {
        const L = rows[y];
        for (let x = 0; x < W; x++) {
          const f = grid[y * W + x];
          if (f === F) { L.wF[x] = 1; L.wE[x] = 0; } else if (f === E) { L.wF[x] = 0; L.wE[x] = 1; }
          else { const ef = Math.exp(this.field[y * W + x]); L.wF[x] = cols[x].mF[y] * ef; L.wE[x] = cols[x].mE[y] / ef; }
        }
        const oldF = L.mF.slice(); L.computeMessages(this);
        for (let x = 0; x < W; x++) { L.mF[x] = (1 - damping) * oldF[x] + damping * L.mF[x]; L.mE[x] = 1 - L.mF[x]; }
      }
      for (let x = 0; x < W; x++) {
        const L = cols[x];
        for (let y = 0; y < H; y++) {
          const f = grid[y * W + x];
          if (f === F) { L.wF[y] = 1; L.wE[y] = 0; } else if (f === E) { L.wF[y] = 0; L.wE[y] = 1; }
          else { const ef = Math.exp(this.field[y * W + x]); L.wF[y] = rows[y].mF[x] * ef; L.wE[y] = rows[y].mE[x] / ef; }
        }
        const oldF = L.mF.slice(); L.computeMessages(this);
        for (let y = 0; y < H; y++) { L.mF[y] = (1 - damping) * oldF[y] + damping * L.mF[y]; L.mE[y] = 1 - L.mF[y]; }
      }
      if (reinforce > 0) {
        for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
          if (grid[y * W + x] !== U) continue;
          const a = rows[y].mF[x] * cols[x].mF[y], b = rows[y].mE[x] * cols[x].mE[y];
          const bel = (a + b) > 0 ? a / (a + b) : 0.5;
          let f = this.field[y * W + x] + reinforce * (2 * bel - 1);
          this.field[y * W + x] = f > 3 ? 3 : f < -3 ? -3 : f;
        }
      }
    }
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
      const f = grid[y * W + x];
      if (f === F) this.belief[y * W + x] = 1;
      else if (f === E) this.belief[y * W + x] = 0;
      else {
        const a = rows[y].mF[x] * cols[x].mF[y], b = rows[y].mE[x] * cols[x].mE[y];
        this.belief[y * W + x] = (a + b) > 0 ? a / (a + b) : 0.5;
      }
    }
  }
  // Fix the most polarized cells in batches, propagating exactly after
  // each batch; a contradicting batch is halved, and a single
  // contradicting cell is flipped.
  decimate(rng, budget, damping, batch0, noiseAmp, reinforce = 0) {
    let st = this.propagate();
    if (st === 'solved') return true;
    if (st === 'contradiction') return false;
    this.runBP(35, damping, reinforce);
    let batch = batch0;
    let guard = 0;
    let lastUnknowns = this.unknowns, stall = 0;
    while (this.unknowns > 0 && guard++ < 300 && this.work < budget) {
      if (this.unknowns === lastUnknowns) { if (++stall >= 8) break; } else { stall = 0; lastUnknowns = this.unknowns; }
      const cells = [];
      for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === U) cells.push(i);
      cells.sort((a, b) => (Math.abs(this.belief[b] - 0.5) + rng() * noiseAmp) - (Math.abs(this.belief[a] - 0.5) + rng() * noiseAmp));
      const mark = this.trail.length;
      let take = 0;
      while (take < cells.length && take < batch && Math.abs(this.belief[cells[take]] - 0.5) > 0.49) take++;
      if (take === 0) take = 1;
      const batchCells = [];
      for (let i = 0; i < take; i++) { const c = cells[i]; const v = this.belief[c] >= 0.5 ? F : E; this.set(c, v); this.decimFixed.set(c, Math.abs(this.belief[c] - 0.5)); batchCells.push([c, v]); }
      st = this.propagate();
      if (st === 'solved') return true;
      if (st !== 'contradiction') this.batches.push(batchCells);
      if (st === 'contradiction') {
        this.undo(mark);
        if (take <= 1) {
          const c = cells[0];
          this.set(c, this.belief[c] >= 0.5 ? E : F);
          st = this.propagate();
          if (st === 'solved') return true;
          if (st === 'contradiction') {
            st = this.bisectRepair(24);
            if (st === 'solved') return true;
            if (st === 'contradiction') return false;
          }
          batch = Math.max(1, (batch0 / 4) | 0);
        } else { batch = Math.max(1, (batch / 2) | 0); continue; }
      }
      this.runBP(10, damping, reinforce);
      batch = Math.min(batch0, batch * 2);
      if (this.unknowns <= 320) break;
    }
    return this.unknowns === 0 && this.verify();
  }
  // Probing DFS on the residual unknowns, branching on the most
  // polarized cell and trying its majority value first.
  dfsFinish(budget) {
    this.dfsConflicts.clear();
    this.trackConflicts = true;
    const stack = [];
    let st = this.propagate();
    if (st === 'solved') { this.trackConflicts = false; return true; }
    if (st === 'contradiction') { this.trackConflicts = false; return false; }
    const backtrack = () => {
      while (stack.length) {
        const fr = stack[stack.length - 1];
        this.undo(fr.mark);
        if (!fr.triedSecond) { fr.triedSecond = true; this.set(fr.cell, fr.first === F ? E : F); { this.trackConflicts = false; return true; } }
        stack.pop();
      }
      { this.trackConflicts = false; return false; }
    };
    while (this.work < budget) {
      this.nodes++;
      if (this.nodes % 150 === 0) this.runBP(8, 0.5);
      const cells = [];
      for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === U) cells.push(i);
      if (!cells.length) { this.trackConflicts = false; return this.verify(); }
      cells.sort((a, b) => Math.abs(this.belief[b] - 0.5) - Math.abs(this.belief[a] - 0.5));
      let branched = false;
      let bestCell = -1, bestScore = -1;
      for (const cell of cells.slice(0, 24)) {
        this.work += 400;
        if (this.grid[cell] !== U) continue;
        const mark = this.trail.length;
        this.set(cell, F); st = this.propagate();
        if (st === 'solved') { this.trackConflicts = false; return true; }
        const contraF = st === 'contradiction';
        const dedF = new Map();
        for (let t = mark; t < this.trail.length; t++) dedF.set(this.trail[t], this.grid[this.trail[t]]);
        this.undo(mark);
        this.set(cell, E); st = this.propagate();
        if (st === 'solved') { this.trackConflicts = false; return true; }
        const contraE = st === 'contradiction';
        if (contraF && contraE) { st = 'contradiction'; break; }
        if (contraF || contraE) {
          this.undo(mark); this.set(cell, contraF ? E : F); st = this.propagate();
          if (st === 'solved') { this.trackConflicts = false; return true; }
          if (st === 'contradiction') break;
          branched = true; continue;
        }
        const dedE = new Map();
        for (let t = mark; t < this.trail.length; t++) dedE.set(this.trail[t], this.grid[this.trail[t]]);
        this.undo(mark);
        const bScore = (dedF.size + 1) * (dedE.size + 1) + Math.abs(this.belief[cell] - 0.5);
        if (bScore > bestScore) { bestScore = bScore; bestCell = cell; }
        let inter = false;
        for (const [c, v] of dedF) if (dedE.get(c) === v && this.grid[c] === U) { this.set(c, v); inter = true; }
        if (inter) { st = this.propagate(); if (st === 'solved') { this.trackConflicts = false; return true; } if (st === 'contradiction') break; branched = true; }
      }
      if (st === 'contradiction') { if (!backtrack()) { this.trackConflicts = false; return false; } st = this.propagate(); if (st === 'solved') { this.trackConflicts = false; return true; } continue; }
      if (branched) continue;
      let bc = -1, bp = -1;
      if (bestCell >= 0 && this.grid[bestCell] === U) bc = bestCell;
      else for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === U) {
        const pol = Math.abs(this.belief[i] - 0.5);
        if (pol > bp) { bp = pol; bc = i; }
      }
      if (bc < 0) { this.trackConflicts = false; return this.verify(); }
      const mark = this.trail.length;
      const first = this.belief[bc] >= 0.5 ? F : E;
      stack.push({ mark, cell: bc, first, triedSecond: false });
      this.set(bc, first);
      st = this.propagate();
      if (st === 'solved') { this.trackConflicts = false; return true; }
      if (st === 'contradiction') { if (!backtrack()) { this.trackConflicts = false; return false; } st = this.propagate(); if (st === 'solved') { this.trackConflicts = false; return true; } }
    }
    { this.trackConflicts = false; return false; }
  }
  solve(budget, seed) {
    const attempts = [
      { damping: 0.5, batch0: 256, noise: 0, reinforce: 0 },
      { damping: 0.7, batch0: 128, noise: 0.005, reinforce: 0 },
      { damping: 0.5, batch0: 192, noise: 0.005, reinforce: 0.12 },
      { damping: 0.4, batch0: 64, noise: 0.01, reinforce: 0 },
      { damping: 0.5, batch0: 128, noise: 0.01, reinforce: 0.25 },
      { damping: 0.6, batch0: 256, noise: 0.02, reinforce: 0.06 },
      { damping: 0.5, batch0: 64, noise: 0.005, reinforce: 0.35 },
      { damping: 0.45, batch0: 96, noise: 0.04, reinforce: 0.1 },
    ];
    for (let a = 0; a < attempts.length && this.work < budget; a++) {
      const at = attempts[a];
      const rng = makeRng((seed ^ Math.imul(a + 1, 2654435761)) >>> 0);
      this.undo(0);
      this.field.fill(0);
      for (const L of this.rows) { L.mF.fill(0.5); L.mE.fill(0.5); }
      for (const L of this.cols) { L.mF.fill(0.5); L.mE.fill(0.5); }
      const frac = a === attempts.length - 1 ? 1 : a === 0 ? 0.55 : 0.5;
      const perAttempt = this.work + Math.floor((budget - this.work) * frac);
      this.decimFixed.clear();
      this.batches = [];
    this.dfsConflicts = new Set();
    this.trackConflicts = false;
      let decBudget = this.work + Math.floor((perAttempt - this.work) * 0.6);
      if (this.decimate(rng, decBudget, at.damping, at.batch0, at.noise, at.reinforce || 0)) return true;
      if (this.unknowns === 0) return this.verify();
      for (let repair = 0; repair < 3 && this.work < perAttempt; repair++) {
        const dfsBudget = this.work + Math.floor((perAttempt - this.work) * (repair === 2 ? 1 : 0.55));
        if (this.dfsFinish(dfsBudget)) return true;
        if (this.unknowns === 0) return this.verify();
        if (repair === 2 || this.work >= perAttempt) break;
        // The residual is unsatisfiable: some decimation fix is wrong.
        // Release fixes along the conflicting line until consistent,
        // then decimate again from the repaired grid.
        let st = this.propagate();
        if (st === 'solved') return true;
        if (st === 'contradiction') {
          st = this.bisectRepair(24);
          if (st === 'solved') return true;
          if (st === 'contradiction') break;
        } else {
          const suspects = [...this.dfsConflicts].filter((c) => this.decimFixed.has(c));
          if (suspects.length) {
            suspects.sort((a, b) => this.decimFixed.get(a) - this.decimFixed.get(b));
            const flips = suspects.slice(0, 8).map((c) => [c, this.grid[c] === F ? E : F]);
            st = this.releaseFixes(new Set(suspects));
            if (st === 'solved') return true;
            for (const [c, v] of flips) { this.set(c, v); this.decimFixed.set(c, 0); this.batches.push([[c, v]]); }
            st = this.propagate();
            if (st === 'solved') return true;
            if (st === 'contradiction') {
              st = this.bisectRepair(24);
              if (st === 'solved') return true;
              if (st === 'contradiction') break;
            }
          } else {
            const fixed = [...this.decimFixed.entries()].filter(([c]) => this.grid[c] !== U);
            if (!fixed.length) break;
            fixed.sort((x, y) => x[1] - y[1]);
            const release = new Set(fixed.slice(0, Math.max(16, Math.floor(fixed.length * 0.12))).map(([c]) => c));
            st = this.releaseFixes(release);
            if (st === 'solved') return true;
            if (st === 'contradiction') {
              st = this.bisectRepair(24);
              if (st === 'solved') return true;
              if (st === 'contradiction') break;
            }
          }
        }
        this.runBP(12, at.damping, at.reinforce || 0);
        decBudget = this.work + Math.floor((perAttempt - this.work) * 0.5);
        if (this.decimate(rng, decBudget, at.damping, at.batch0, at.noise, at.reinforce || 0)) return true;
        if (this.unknowns === 0) return this.verify();
      }
    }
    return this.unknowns === 0 && this.verify();
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Work units are roughly automaton state visits; measured locally
// at about 50M a second on hard sets, so the cap lands near 33
// seconds locally and keeps the slower server sandbox inside the
// 60-second wall even if every attempt is spent.
const GLOBAL_WORK = 1650000000;
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
const results = new Map();
let spent = 0;
// Small puzzles first: their points are cheap and certain. The large
// tier then shares what remains, each keeping a reserve for the
// large puzzles still to come, with further passes for leftovers.
const order = [...puzzles].sort((a, b) => a.p.width * a.p.height - b.p.width * b.p.height);
const isBig = (p) => p.width * p.height >= 2500;
let bigLeft = order.filter(({ p }) => isBig(p)).length;
for (const { id, p } of puzzles) {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, new Int8Array(p.width * p.height), null));
}
for (const { id, p } of order) {
  const cells = p.width * p.height;
  let slice;
  if (cells < 1000) slice = 40000000;
  else if (cells < 2500) slice = 250000000;
  else { slice = Math.floor((GLOBAL_WORK - spent) / bigLeft); bigLeft--; }
  const solver = new Solver(p);
  const ok = solver.solve(Math.max(0, Math.min(slice, GLOBAL_WORK - spent)), seedOf(p));
  spent += solver.work;
  results.set(id, { grid: solver.grid.slice(), belief: solver.belief.slice(), solved: ok && solver.verify(), p });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, solver.grid, solver.belief));
}
for (let pass = 0; pass < 2 && spent < GLOBAL_WORK; pass++) {
  const left = order.filter(({ id }) => !results.get(id).solved);
  if (!left.length) break;
  for (const { id, p } of left) {
    if (spent >= GLOBAL_WORK) break;
    const share = Math.floor((GLOBAL_WORK - spent) / left.length);
    const solver = new Solver(p);
    const ok = solver.solve(share, (seedOf(p) ^ Math.imul(pass + 7, 2654435761)) >>> 0);
    spent += solver.work;
    if (ok && solver.verify()) {
      results.set(id, { grid: solver.grid.slice(), belief: solver.belief.slice(), solved: true, p });
      writeFileSync(join(O, id, 'solution.txt'), gridText(p, solver.grid, solver.belief));
    }
  }
}
for (const { id, p } of puzzles) {
  mkdirSync(join(O, id), { recursive: true });
  const r = results.get(id);
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, r.grid, r.belief));
}
