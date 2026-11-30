// rubiks-cube-solver-01: a two-phase (Kociemba-style) solver, written from scratch.
//
// How it works. A scrambled cube is reduced in two phases. Phase 1 drives the cube
// into the subgroup G1 = <U, D, R2, F2, L2, B2> (every edge oriented, every corner
// oriented, the four middle-slice edges sitting in the middle slice). Phase 2 then
// solves inside G1, where only quarter turns of U and D and half turns of the other
// faces are needed. Both phases are iterative-deepening depth-first searches guided
// by admissible pruning tables (exact distances in projected coordinate spaces),
// built once at start-up by breadth-first search. The search counts nodes, never
// the clock, so two runs on the same set answer byte for byte alike.
//
// Unlike a first-solution-only solver, this one keeps searching after its first
// solution and keeps every shorter one it finds, up to a fixed node budget per cube,
// so the answers come out well under 22 moves on the 16-18 move scrambles here.
//
// Coordinates (all my own indexing):
//   twist  corner orientation, base-3 number of co[0..6]            (0..2186)
//   flip   edge orientation, base-2 number of eo[0..10]             (0..2047)
//   slice  middle-slice edges: which 4 of 12 slots hold them (495)
//            times their order in those slots (24)                  (0..11879)
//   cperm  corner permutation, Lehmer code of cp                    (0..40319)
//   eperm8 U/D edge permutation, Lehmer code of ep[0..7]            (0..40319)
//   sperm  middle-slice edge permutation, Lehmer code of ep[8..11]  (0..23)
// Phase 1 prunes with max(dist(twist, slice), dist(flip, slice)); phase 2 with
// max(dist(cperm, sperm), dist(eperm8, sperm)).
//
// Run: node main.ts (Node 22; plain JavaScript, no types to strip). It reads
// $MAKEFUN_INPUT_DIR (default /input) and writes $MAKEFUN_OUTPUT_DIR (/output),
// one solution.txt per instance id.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- the cube
// Faces U R F D L B. Corners 0..7: URF UFL ULB UBR DFR DLF DBL DRB.
// Edges 0..11: UR UF UL UB DR DF DL DB FR FL BL BR.
// A move is face*3 + power (power 0 quarter, 1 half, 2 counter-quarter).
const FACES = 'URFDLB';
const MOVE_NAME = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// The six quarter turns, as the kit's subject defines them: for each face, which
// cubie moves into each slot and how much its orientation changes. Applying a
// turn replaces slot i with the cubie the table names, adding the table's twist.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Compose each of the 18 moves once: move m is face (m/3) turned (m%3)+1 times.
function composeMove(face, times) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let t = 0; t < times; t++) {
    const b = BASIC[face];
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = cp[b.cp[i]]; nco[i] = (co[b.cp[i]] + b.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = ep[b.ep[i]]; neo[i] = (eo[b.ep[i]] + b.eo[i]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
  return { cp, co, ep, eo };
}
const MOVE18 = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE18.push(composeMove(f, p + 1));

function freshCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// Apply a composed move to a cube, in place.
function applyMove(c, m) {
  const mv = MOVE18[m];
  const ncp = new Array(8);
  const nco = new Array(8);
  const nep = new Array(12);
  const neo = new Array(12);
  for (let i = 0; i < 8; i++) { ncp[i] = c.cp[mv.cp[i]]; nco[i] = (c.co[mv.cp[i]] + mv.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = c.ep[mv.ep[i]]; neo[i] = (c.eo[mv.ep[i]] + mv.eo[i]) % 2; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
}

// ---------------------------------------------------------------- facelets
// Facelet indices (0..53; faces U R F D L B, nine each, row by row) of each
// cubie slot, U/D facelet first for corners.
const CORNER_FACELETS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELETS = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLORS = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLORS = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function parseCube(text) {
  const s = text.trim();
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  if (s[4] !== 'U' || s[13] !== 'R' || s[22] !== 'F' || s[31] !== 'D' || s[40] !== 'L' || s[49] !== 'B') return null;
  const c = freshCube();
  const seenC = new Set();
  const seenE = new Set();
  for (let i = 0; i < 8; i++) {
    const pos = CORNER_FACELETS[i];
    let ori = -1;
    for (let k = 0; k < 3; k++) {
      const ch = s[pos[k]];
      if (ch === 'U' || ch === 'D') { ori = k; break; }
    }
    if (ori < 0) return null;
    const cols = s[pos[ori]] + s[pos[(ori + 1) % 3]] + s[pos[(ori + 2) % 3]];
    const j = CORNER_COLORS.indexOf(cols);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const pos = EDGE_FACELETS[i];
    const a = s[pos[0]];
    const b = s[pos[1]];
    let j = EDGE_COLORS.indexOf(a + b);
    let o = 0;
    if (j < 0) { j = EDGE_COLORS.indexOf(b + a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// Render a cube back to its facelet string (round-trip check for the parser).
function renderCube(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) out[CORNER_FACELETS[i][(n + c.co[i]) % 3]] = CORNER_COLORS[c.cp[i]][n];
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) out[EDGE_FACELETS[i][(n + c.eo[i]) % 2]] = EDGE_COLORS[c.ep[i]][n];
  }
  return out.join('');
}

// ---------------------------------------------------------------- combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
}

// Lehmer code of a permutation of 0..n-1.
function lehmer(arr) {
  let code = 0;
  for (let i = 0; i < arr.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < arr.length; j++) if (arr[j] < arr[i]) smaller++;
    code = code * (arr.length - i) + smaller;
  }
  return code;
}

// Inverse: fill `out` with the permutation of 0..n-1 whose Lehmer code is `code`.
function unlehmer(code, n, out) {
  const pool = [];
  for (let i = 0; i < n; i++) pool[i] = i;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (code / f) | 0;
    code = code % f;
    out[i] = pool.splice(idx, 1)[0];
  }
}

// ---------------------------------------------------------------- coordinates
function twistOf(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = v * 3 + co[i];
  return v;
}
function flipOf(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = v * 2 + eo[i];
  return v;
}
// Slice coordinate: combination rank of the four slots holding slice edges
// (edges 8..11) times 24, plus the Lehmer code of those edges' order.
function sliceCoordOf(ep) {
  const pos = [];
  const vals = [];
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) { pos.push(i); vals.push(ep[i] - 8); }
  }
  let comb = 0;
  for (let k = 0; k < 4; k++) comb += cnk(pos[k], k + 1);
  return comb * 24 + lehmer(vals);
}
function cornerPermOf(cp) { return lehmer(cp); }
function edgePerm8Of(ep) { return lehmer(ep.slice(0, 8)); }
function slicePermOf(ep) { return lehmer([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]); }

function setTwist(c, v) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = v % 3; sum += c.co[i]; v = (v / 3) | 0; }
  c.co[7] = (3 - (sum % 3)) % 3;
  for (let i = 0; i < 8; i++) c.cp[i] = i;
}
function setFlip(c, v) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = v % 2; sum += c.eo[i]; v = (v / 2) | 0; }
  c.eo[11] = (2 - (sum % 2)) % 2;
  for (let i = 0; i < 12; i++) c.ep[i] = i;
}
function setSlice(c, v) {
  const comb = (v / 24) | 0;
  const perm = v % 24;
  // Unrank the combination: the k-th chosen slot (k = 3..0) is the largest p
  // with C(p, k+1) <= what is left of the rank.
  const pos = [0, 0, 0, 0];
  let rem = comb;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (p + 1 <= 11 && cnk(p + 1, k + 1) <= rem) p++;
    pos[k] = p;
    rem -= cnk(p, k + 1);
  }
  const order = [0, 0, 0, 0];
  unlehmer(perm, 4, order);
  for (let i = 0; i < 12; i++) c.ep[i] = -1;
  for (let k = 0; k < 4; k++) c.ep[pos[k]] = 8 + order[k];
  let e = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] === -1) c.ep[i] = e++;
  for (let i = 0; i < 12; i++) c.eo[i] = 0;
  for (let i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; }
}
function setCornerPerm(c, v) {
  unlehmer(v, 8, c.cp);
  for (let i = 0; i < 8; i++) c.co[i] = 0;
}
function setEdgePerm8(c, v) {
  unlehmer(v, 8, c.ep);
  for (let i = 8; i < 12; i++) c.ep[i] = i;
  for (let i = 0; i < 12; i++) c.eo[i] = 0;
}

// ---------------------------------------------------------------- move tables
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 11880;
const N_SLICE_COMB = 495;
const N_CPERM = 40320;
const N_EPERM8 = 40320;
const N_SPERM = 24;

// Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const M2IDX = new Int8Array(18).fill(-1);
for (let i = 0; i < MOVES2.length; i++) M2IDX[MOVES2[i]] = i;

let twistT;
let flipT;
let sliceT;
let cornerPermT;
let edgePerm8T;
let sliceCombT;
let slicePermT;

function buildMoveTables() {
  const c = freshCube();
  twistT = new Int32Array(N_TWIST * 18);
  for (let t = 0; t < N_TWIST; t++) {
    setTwist(c, t);
    for (let m = 0; m < 18; m++) {
      const d = freshCube();
      d.cp = c.cp.slice(); d.co = c.co.slice(); d.ep = c.ep.slice(); d.eo = c.eo.slice();
      applyMove(d, m);
      twistT[t * 18 + m] = twistOf(d.co);
    }
  }
  flipT = new Int32Array(N_FLIP * 18);
  for (let f = 0; f < N_FLIP; f++) {
    setFlip(c, f);
    for (let m = 0; m < 18; m++) {
      const d = freshCube();
      d.cp = c.cp.slice(); d.co = c.co.slice(); d.ep = c.ep.slice(); d.eo = c.eo.slice();
      applyMove(d, m);
      flipT[f * 18 + m] = flipOf(d.eo);
    }
  }
  sliceT = new Int32Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    setSlice(c, s);
    for (let m = 0; m < 18; m++) {
      const d = freshCube();
      d.cp = c.cp.slice(); d.co = c.co.slice(); d.ep = c.ep.slice(); d.eo = c.eo.slice();
      applyMove(d, m);
      sliceT[s * 18 + m] = sliceCoordOf(d.ep);
    }
  }
  cornerPermT = new Int32Array(N_CPERM * 10);
  for (let p = 0; p < N_CPERM; p++) {
    setCornerPerm(c, p);
    for (let mi = 0; mi < 10; mi++) {
      const d = freshCube();
      d.cp = c.cp.slice(); d.co = c.co.slice(); d.ep = c.ep.slice(); d.eo = c.eo.slice();
      applyMove(d, MOVES2[mi]);
      cornerPermT[p * 10 + mi] = cornerPermOf(d.cp);
    }
  }
  edgePerm8T = new Int32Array(N_EPERM8 * 10);
  for (let p = 0; p < N_EPERM8; p++) {
    setEdgePerm8(c, p);
    for (let mi = 0; mi < 10; mi++) {
      const d = freshCube();
      d.cp = c.cp.slice(); d.co = c.co.slice(); d.ep = c.ep.slice(); d.eo = c.eo.slice();
      applyMove(d, MOVES2[mi]);
      edgePerm8T[p * 10 + mi] = edgePerm8Of(d.ep);
    }
  }
  // The slice-combination transition does not depend on the slice order, so a
  // representative with order 0 gives the whole table.
  sliceCombT = new Int16Array(N_SLICE_COMB * 18);
  for (let sc = 0; sc < N_SLICE_COMB; sc++) {
    for (let m = 0; m < 18; m++) sliceCombT[sc * 18 + m] = (sliceT[sc * 24 * 18 + m] / 24) | 0;
  }
  // In phase 2 the slice edges live in slots 8..11, whose combination rank is
  // 494, so a slice coordinate there is 494*24 + sperm.
  slicePermT = new Uint8Array(N_SPERM * 10);
  for (let sp = 0; sp < N_SPERM; sp++) {
    for (let mi = 0; mi < 10; mi++) slicePermT[sp * 10 + mi] = sliceT[(494 * 24 + sp) * 18 + MOVES2[mi]] % 24;
  }
}

// ---------------------------------------------------------------- pruning tables
let pTwistSlice;
let pFlipSlice;
let pCornerSlice;
let pEdgeSlice;

// Breadth-first search from `start` (the solved state's index in this
// coordinate space) over a coordinate space. `step(state, move)` returns the
// neighbouring state; `moves` the move list.
function buildPrune(size, start, moves, step) {
  const table = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  table[start] = 0;
  queue[0] = start;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = table[s] + 1;
    for (let k = 0; k < moves.length; k++) {
      const t = step(s, moves[k]);
      if (table[t] === 255) { table[t] = d; queue[tail++] = t; }
    }
  }
  return table;
}

const ALL18 = [];
for (let m = 0; m < 18; m++) ALL18.push(m);

function buildPruneTables() {
  // The solved cube has twist 0 and flip 0, but its slice edges sit in slots
  // 8..11, whose combination rank is 494 — so the solved state of the
  // (orientation, slice) spaces is index 494, not 0. The phase-2 spaces put
  // the solved state at index 0 (corner and edge permutations 0, slice order 0).
  const SOLVED_SLICE_COMB = 494;
  pTwistSlice = buildPrune(N_TWIST * N_SLICE_COMB, SOLVED_SLICE_COMB, ALL18, (s, m) => {
    const tw = (s / N_SLICE_COMB) | 0;
    const sc = s % N_SLICE_COMB;
    return twistT[tw * 18 + m] * N_SLICE_COMB + sliceCombT[sc * 18 + m];
  });
  pFlipSlice = buildPrune(N_FLIP * N_SLICE_COMB, SOLVED_SLICE_COMB, ALL18, (s, m) => {
    const fl = (s / N_SLICE_COMB) | 0;
    const sc = s % N_SLICE_COMB;
    return flipT[fl * 18 + m] * N_SLICE_COMB + sliceCombT[sc * 18 + m];
  });
  pCornerSlice = buildPrune(N_CPERM * N_SPERM, 0, MOVES2, (s, m) => {
    const cp = (s / N_SPERM) | 0;
    const sp = s % N_SPERM;
    const mi = M2IDX[m];
    return cornerPermT[cp * 10 + mi] * N_SPERM + slicePermT[sp * 10 + mi];
  });
  pEdgeSlice = buildPrune(N_EPERM8 * N_SPERM, 0, MOVES2, (s, m) => {
    const ep = (s / N_SPERM) | 0;
    const sp = s % N_SPERM;
    const mi = M2IDX[m];
    return edgePerm8T[ep * 10 + mi] * N_SPERM + slicePermT[sp * 10 + mi];
  });
}

function initTables() {
  buildMoveTables();
  buildPruneTables();
}

// ---------------------------------------------------------------- the search// Moves allowed after a move of face `last` (6 = none yet): never the same face
// twice running, and opposite faces only in the order U D, R L, F B (the two
// orders reach the same cubes, since opposite faces commute).
function allowedMoves(moves) {
  const out = [];
  for (let last = 0; last <= 6; last++) {
    const list = [];
    for (const m of moves) {
      const f = (m / 3) | 0;
      if (last === 6 || (f !== last && f !== last - 3)) list.push(m);
    }
    out.push(list);
  }
  return out;
}
const NEXT1 = allowedMoves(ALL18);
const NEXT2 = allowedMoves(MOVES2);

const h1 = (tw, fl, sc) => {
  const a = pTwistSlice[tw * N_SLICE_COMB + sc];
  const b = pFlipSlice[fl * N_SLICE_COMB + sc];
  return a > b ? a : b;
};
const h2 = (cp, ep, sp) => {
  const a = pCornerSlice[cp * N_SPERM + sp];
  const b = pEdgeSlice[ep * N_SPERM + sp];
  return a > b ? a : b;
};

const path = new Int8Array(32);
let bestMoves = null;
let bestLen = 23;
let nodeCount = 0;
let nodeLimit = 0;
let outOfNodes = false;
let stopAtFirst = false;

// Phase 2: depth-first search inside G1 for `togo` moves from (cp, ep, sp).
// `depth` is the absolute position in path (phase-1 moves already occupy 0..d1).
function dfs2(depth, togo, cp, ep, sp, last) {
  nodeCount++;
  if (nodeCount > nodeLimit) { outOfNodes = true; return false; }
  if (togo === 0) return h2(cp, ep, sp) === 0;
  if (h2(cp, ep, sp) > togo) return false;
  const next = NEXT2[last];
  for (let i = 0; i < next.length; i++) {
    const m = next[i];
    const mi = M2IDX[m];
    path[depth] = m;
    if (dfs2(depth + 1, togo - 1, cornerPermT[cp * 10 + mi], edgePerm8T[ep * 10 + mi], slicePermT[sp * 10 + mi], (m / 3) | 0)) return true;
    if (outOfNodes) return false;
  }
  return false;
}

// Try phase 2 from the end of a phase-1 path of length d1. The phase-1 moves
// are replayed on the scrambled cube itself: the coordinates phase 2 needs are
// those of the scrambled cube after the phase-1 path, not of a solved cube.
let startCp;
let startCo;
let startEp;
let startEo;
function tryPhase2(d1) {
  const c = { cp: startCp.slice(), co: startCo.slice(), ep: startEp.slice(), eo: startEo.slice() };
  for (let i = 0; i < d1; i++) applyMove(c, path[i]);
  const cp = cornerPermOf(c.cp);
  const ep = edgePerm8Of(c.ep);
  const sp = slicePermOf(c.ep);
  const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
  const d2min = h2(cp, ep, sp);
  for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
    if (dfs2(d1, d2, cp, ep, sp, last)) {
      bestMoves = Array.from(path.subarray(0, d1 + d2));
      bestLen = d1 + d2;
      if (stopAtFirst) outOfNodes = true;
      return;
    }
    if (outOfNodes) return;
  }
}

// Phase 1: iterative-deepening search for `togo` moves into G1.
function dfs1(depth, togo, tw, fl, sc, last) {
  nodeCount++;
  if (nodeCount > nodeLimit) { outOfNodes = true; return; }
  if (togo === 0) {
    // In G1 only when orientation and slice are all solved. Skip the leaf when
    // its last move is a phase-2 move: the same full solution is found from a
    // one-shorter phase 1, so this one would only duplicate it.
    if (h1(tw, fl, sc) === 0 && (depth === 0 || M2IDX[path[depth - 1]] < 0)) tryPhase2(depth);
    return;
  }
  if (h1(tw, fl, sc) > togo) return;
  const next = NEXT1[last];
  for (let i = 0; i < next.length; i++) {
    const m = next[i];
    path[depth] = m;
    dfs1(depth + 1, togo - 1, twistT[tw * 18 + m], flipT[fl * 18 + m], sliceCombT[sc * 18 + m], (m / 3) | 0);
    if (outOfNodes) return;
  }
}

// Solve one cube: shortest solution found within `limit` search nodes, at most
// 22 moves. With `firstOnly` it stops at the first solution it finds.
function solveCube(cube, limit, firstOnly) {
  nodeLimit = limit;
  nodeCount = 0;
  outOfNodes = false;
  stopAtFirst = firstOnly;
  bestMoves = null;
  bestLen = 23;
  startCp = cube.cp;
  startCo = cube.co;
  startEp = cube.ep;
  startEo = cube.eo;
  const tw0 = twistOf(cube.co);
  const fl0 = flipOf(cube.eo);
  const sc0 = (sliceCoordOf(cube.ep) / 24) | 0;
  // Phase 1 into G1 is at most 12 moves by the shortest route, but the
  // shortest full solution of a 16-18 move scramble often first reaches G1
  // later (at depth 14-16) and then finishes in a couple of moves, so the
  // search looks past 12 as well, while the best length found keeps pruning it.
  for (let d1 = 0; d1 <= 16 && d1 < bestLen && !outOfNodes; d1++) {
    dfs1(0, d1, tw0, fl0, sc0, 6);
  }
  return bestMoves;
}

// Fixed node budget per axis per cube: the only budget the search knows, so
// two runs on the same set answer alike. Tuned so ten cubes on three axes
// plus table building fit well inside the 60-second wall on one CPU.
const NODES_PER_AXIS = 8000000;

// ---------------------------------------------------------------- other axes
// The two-phase search privileges the U/D axis: phase 1 aims at the subgroup
// <U, D, R2, F2, L2, B2>. The same cube searched with another axis as U/D
// often answers shorter, so each cube is solved three times — once per axis —
// and the shortest answer wins. A whole-cube rotation is a permutation of the
// 54 facelets plus a renaming of the six face letters; both were worked out
// from the 3D geometry (U=+y, D=-y, R=+x, L=-x, F=+z, B=-z):
//   RA turns the cube +90 degrees about the F axis, so old R becomes new U
//      (the R/L axis takes U/D's place); RB turns it -90 degrees about the
//      R axis, so old F becomes new U (the F/B axis takes U/D's place).
// `pos[new]` is the old slot of the facelet now at `new`; `rename` maps an old
// face letter to the letter it carries after the turn; `map` maps a face of the
// turned frame back to the face it was in the original frame, so a solution of
// the turned cube maps back to a solution of the original one.
const ROTATIONS = [
  {
    pos: [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47],
    rename: { U: 'L', R: 'U', F: 'F', D: 'R', L: 'D', B: 'B' },
    map: { L: 'U', U: 'R', F: 'F', R: 'D', D: 'L', B: 'B' },
  },
  {
    pos: [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    rename: { U: 'B', R: 'R', F: 'U', D: 'F', L: 'L', B: 'D' },
    map: { B: 'U', R: 'R', U: 'F', F: 'D', L: 'L', D: 'B' },
  },
];

// The facelet string of the cube turned by `rot`, relabelled so its centres
// read U R F D L B again.
function rotateString(s, rot) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[i] = rot.rename[s[rot.pos[i]]];
  return out.join('');
}

// A move list of the turned cube, mapped back to moves of the original cube
// (same powers: a proper turn keeps clockwise clockwise).
function mapMoves(moves, rot) {
  return moves.map((m) => FACES.indexOf(rot.map[FACES[(m / 3) | 0]]) * 3 + (m % 3));
}

// ---------------------------------------------------------------- driver
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const id of readdirSync(INPUT).sort()) {
  const text = readFileSync(join(INPUT, id, 'cube.txt'), 'utf8');
  const cube = parseCube(text);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  if (renderCube(cube) !== text.trim()) throw new Error(`${id}/cube.txt failed its round trip`);
  // Solve on the U/D axis and on the two turned axes; keep the shortest.
  let moves = solveCube(cube, NODES_PER_AXIS, false);
  for (const rot of ROTATIONS) {
    const turned = parseCube(rotateString(text.trim(), rot));
    if (turned === null) throw new Error(`${id}/cube.txt failed its turn`);
    const sol = solveCube(turned, NODES_PER_AXIS, false);
    if (sol !== null && (moves === null || sol.length < moves.length)) moves = mapMoves(sol, rot);
  }
  if (moves === null) {
    // Extremely unlikely: the budgeted search found nothing at all. Spend a
    // much larger budget on a first solution of at most 22 moves instead.
    moves = solveCube(cube, 50000000, true) ?? [];
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), moves.map(MOVE_NAME).join(' ') + '\n');
}
