// Exhaustive small-case control for the convention of Erdős problem 36,
// derived only from the four upstream definitions (FormalConjectures/ErdosProblems/36.lean
// at google-deepmind/formal-conjectures ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8):
//
//   Overlap A B k        = #{(a, b) in A x B : a - b = k}            (signed, ordered)
//   MaxOverlap A B       = sup over k in Z of Overlap A B k
//   M n                  = inf of MaxOverlap A B over Disjoint A B, A ∪ B = {1..2n}, |A| = |B|
//   MinOverlapQuotient N = (M N : R) / N                             (Lean: x / 0 = 0)
//
// Two independent enumerators are run:
//   literal(n)  : subsets as integer arrays, a Map of differences, a double loop over A x B;
//   bitmask(n)  : Gosper enumeration of n-subsets of 2n bits, popcount(A & (B << k)).
// They must agree wherever both run. Every deliberate change of convention ("mutant")
// is evaluated on the same partitions so that a silent change of convention would show.
//
// Usage: node exhaust.mjs [LITERAL_MAX=9] [BITMASK_MAX=14]   (no packages)
import { createHash } from 'node:crypto';
import { writeFileSync } from 'node:fs';

const LITERAL_MAX = Number(process.argv[2] ?? 9);
const BITMASK_MAX = Number(process.argv[3] ?? 14);

const popcount = (x) => {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  x = (x + (x >>> 4)) & 0x0f0f0f0f;
  return Math.imul(x, 0x01010101) >>> 24;
};

// ---------------------------------------------------------------------------
// Literal enumerator. `ground` is any finite list of distinct integers.
// Returns statistics over ALL ordered pairs (A, B) with A ⊔ B = ground and |A| = |B|.
// ---------------------------------------------------------------------------
function literal(ground, { balanced = true } = {}) {
  const size = ground.length;
  const span = size === 0 ? 0 : Math.max(...ground) - Math.min(...ground);
  let partitions = 0;
  let minMaxSigned = null;   // upstream: min over partitions of max over all k in Z
  let minMaxPositive = null; // mutant: only k > 0
  let minMaxNonneg = null;   // mutant: only k >= 0
  let minMaxAbs = null;      // mutant: unordered |a - b| = d, d >= 1
  let minMaxCyclic = null;   // mutant: a - b = k modulo |ground| (wraparound)
  let minSumCheck = true;    // sum over k of Overlap = |A| * |B|
  let zeroShiftAlwaysZero = true;
  let reflectionHolds = true; // Overlap A B k = Overlap B A (-k)
  const minPerShift = new Map(); // for the mutant max over k of min over partitions
  let argmin = null;
  for (let mask = 0; mask < 2 ** size; mask++) {
    const A = [], B = [];
    for (let i = 0; i < size; i++) (mask & (1 << i) ? A : B).push(ground[i]);
    if (balanced && A.length !== B.length) continue;
    partitions++;
    const count = new Map();
    for (const a of A) for (const b of B) count.set(a - b, (count.get(a - b) ?? 0) + 1);
    const countBA = new Map();
    for (const b of B) for (const a of A) countBA.set(b - a, (countBA.get(b - a) ?? 0) + 1);
    let total = 0, mSigned = 0, mPos = 0, mNonneg = 0, mAbs = 0;
    for (const [k, c] of count) {
      total += c;
      if (c > mSigned) mSigned = c;
      if (k > 0 && c > mPos) mPos = c;
      if (k >= 0 && c > mNonneg) mNonneg = c;
      const d = Math.abs(k);
      const both = d === 0 ? c : c + (count.get(-k) ?? 0);
      if (d >= 1 && both > mAbs) mAbs = both;
      if ((countBA.get(-k) ?? 0) !== c) reflectionHolds = false;
    }
    if (total !== A.length * B.length) minSumCheck = false;
    if ((count.get(0) ?? 0) !== 0) zeroShiftAlwaysZero = false;
    let mCyc = 0;
    if (size > 0) {
      const res = new Array(size).fill(0);
      for (const [k, c] of count) res[((k % size) + size) % size] += c;
      mCyc = Math.max(...res);
    }
    // every integer shift in [-span-1, span+1] takes part in the swapped-order mutant
    for (let k = -span - 1; k <= span + 1; k++) {
      const c = count.get(k) ?? 0;
      const old = minPerShift.get(k);
      if (old === undefined || c < old) minPerShift.set(k, c);
    }
    if (minMaxSigned === null || mSigned < minMaxSigned) { minMaxSigned = mSigned; argmin = { A, B }; }
    if (minMaxPositive === null || mPos < minMaxPositive) minMaxPositive = mPos;
    if (minMaxNonneg === null || mNonneg < minMaxNonneg) minMaxNonneg = mNonneg;
    if (minMaxAbs === null || mAbs < minMaxAbs) minMaxAbs = mAbs;
    if (minMaxCyclic === null || mCyc < minMaxCyclic) minMaxCyclic = mCyc;
  }
  const maxMin = partitions === 0 ? null : Math.max(0, ...minPerShift.values());
  return { size, partitions, minMaxSigned, minMaxPositive, minMaxNonneg, minMaxAbs, minMaxCyclic,
    maxMin, minSumCheck, zeroShiftAlwaysZero, reflectionHolds, argmin };
}

// ---------------------------------------------------------------------------
// Bitmask enumerator for the ground set {1..2n} (bit i <-> element i + 1), n >= 1.
// ---------------------------------------------------------------------------
function bitmask(n) {
  const size = 2 * n;
  const full = size === 32 ? 0xffffffff : (2 ** size - 1);
  let partitions = 0, minMaxSigned = Infinity, minMaxPositive = Infinity, minMaxAbs = Infinity,
    minMaxCyclic = Infinity, minimizers = 0;
  const minPerShift = new Int32Array(2 * size + 1).fill(1 << 30); // index k + size
  const ov = new Int32Array(2 * size + 1);
  let A = 2 ** n - 1; // smallest n-subset
  const limit = 2 ** size;
  while (A < limit) {
    const B = full ^ A;
    partitions++;
    let mSigned = 0, mPos = 0, mAbs = 0, mCyc = 0;
    ov[size] = popcount(A & B); // k = 0
    for (let k = 1; k < size; k++) {
      // a - b = k  <=>  bit(a) set in A and bit(a - k) set in B
      const plus = popcount(A & ((B << k) & full));
      const minus = popcount(B & ((A << k) & full)); // a - b = -k
      ov[size + k] = plus; ov[size - k] = minus;
      if (plus > mSigned) mSigned = plus;
      if (minus > mSigned) mSigned = minus;
      if (plus > mPos) mPos = plus;
      if (plus + minus > mAbs) mAbs = plus + minus;
    }
    ov[0] = 0; ov[2 * size] = 0; // |k| = size is impossible
    for (let r = 0; r < size; r++) { // residues modulo size
      const c = r === 0 ? ov[size] : ov[size + r] + ov[r];
      if (c > mCyc) mCyc = c;
    }
    for (let i = 0; i <= 2 * size; i++) if (ov[i] < minPerShift[i]) minPerShift[i] = ov[i];
    if (mSigned < minMaxSigned) { minMaxSigned = mSigned; minimizers = 1; }
    else if (mSigned === minMaxSigned) minimizers++;
    if (mPos < minMaxPositive) minMaxPositive = mPos;
    if (mAbs < minMaxAbs) minMaxAbs = mAbs;
    if (mCyc < minMaxCyclic) minMaxCyclic = mCyc;
    // Gosper's hack: next integer with the same popcount
    const c = A & -A, r = A + c;
    A = (((r ^ A) / c) >>> 2 | r) >>> 0;
    if (c === 0) break;
  }
  let maxMin = 0;
  for (const v of minPerShift) if (v > maxMin) maxMin = v;
  return { size, partitions, minMaxSigned, minMaxPositive, minMaxAbs, minMaxCyclic, maxMin, minimizers };
}

const binom = (m, k) => { let r = 1n; for (let i = 1n; i <= BigInt(k); i++) r = r * (BigInt(m) - BigInt(k) + i) / i; return Number(r); };
const range = (lo, len) => Array.from({ length: len }, (_, i) => lo + i);
const leanDiv = (p, q) => (q === 0 ? '0 (Lean: x/0 = 0)' : `${p}/${q}`);
const fail = [];
const check = (cond, msg) => { if (!cond) fail.push(msg); };

const rows = [];
for (let n = 0; n <= Math.max(LITERAL_MAX, BITMASK_MAX); n++) {
  const row = { n };
  if (n <= LITERAL_MAX) {
    const one = literal(range(1, 2 * n));       // upstream ground set {1..2n}
    const zero = literal(range(0, 2 * n));      // project-internal labels {0..2n-1}
    const far = literal(range(-7, 2 * n));      // any other translate
    const oddLo = literal(range(0, 2 * n + 1)); // off-by-one interval {0..2n}
    const oddHi = literal(range(1, 2 * n + 1)); // off-by-one interval {1..2n+1}
    const free = literal(range(1, 2 * n), { balanced: false }); // no |A| = |B| condition
    row.literal = one;
    check(one.partitions === binom(2 * n, n), `n=${n}: partition count`);
    check(one.minSumCheck && one.zeroShiftAlwaysZero && one.reflectionHolds, `n=${n}: identities`);
    for (const key of ['minMaxSigned', 'minMaxPositive', 'minMaxNonneg', 'minMaxAbs', 'minMaxCyclic', 'maxMin', 'partitions'])
      check(one[key] === zero[key] && one[key] === far[key], `n=${n}: translation invariance of ${key}`);
    row.translationInvariant = true;
    row.oddInterval = { partitions0: oddLo.partitions, partitions1: oddHi.partitions, leanValue: 'sInf ∅ = 0' };
    check(oddLo.partitions === 0 && oddHi.partitions === 0, `n=${n}: odd interval has a balanced partition`);
    row.unbalancedMin = free.minMaxSigned;
    check(free.minMaxSigned === 0, `n=${n}: unbalanced minimum`);
  }
  if (n >= 1 && n <= BITMASK_MAX) {
    const t0 = Date.now();
    row.bitmask = bitmask(n);
    row.bitmask.ms = Date.now() - t0;
    check(row.bitmask.partitions === binom(2 * n, n), `n=${n}: bitmask partition count`);
    if (row.literal) for (const key of ['minMaxSigned', 'minMaxPositive', 'minMaxAbs', 'minMaxCyclic', 'maxMin', 'partitions'])
      check(row.bitmask[key] === row.literal[key], `n=${n}: literal vs bitmask ${key}`);
  }
  const M = row.literal ? row.literal.minMaxSigned : row.bitmask.minMaxSigned;
  row.M = M;
  row.quotient = leanDiv(M, n);
  row.quotientMutant2n = leanDiv(M, 2 * n);
  rows.push(row);
  console.error(`[${n}/${Math.max(LITERAL_MAX, BITMASK_MAX)}] M=${M}`);
}

// ---------------------------------------------------------------------------
// Report
// ---------------------------------------------------------------------------
const pick = (r, key) => (r.literal ? r.literal[key] : r.bitmask[key]) ?? '-';
const lines = [];
lines.push('n | C(2n,n) | M(n) min-max signed | M/n | M/(2n) mutant | max-min mutant | k>0 only | k>=0 only | |a-b| mutant | cyclic mutant | minimizers');
for (const r of rows) {
  lines.push([r.n, pick(r, 'partitions'), r.M, r.quotient, r.quotientMutant2n, pick(r, 'maxMin'), pick(r, 'minMaxPositive'),
    r.literal ? r.literal.minMaxNonneg : '-', pick(r, 'minMaxAbs'), pick(r, 'minMaxCyclic'), r.bitmask ? r.bitmask.minimizers : (r.n === 0 ? 1 : '-')].join(' | '));
}
const canonical = rows.map((r) => `${r.n} ${r.M}`).join('\n') + '\n';
const digest = createHash('sha256').update(canonical).digest('hex');
const out = {
  definition: 'google-deepmind/formal-conjectures@ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 FormalConjectures/ErdosProblems/36.lean',
  literalMax: LITERAL_MAX, bitmaskMax: BITMASK_MAX,
  M: rows.map((r) => r.M),
  canonicalSha256: digest,
  failures: fail,
  rows: rows.map((r) => ({ ...r, literal: r.literal && { ...r.literal }, bitmask: r.bitmask })),
};
writeFileSync(new URL('./exhaust-result.json', import.meta.url), JSON.stringify(out, null, 1) + '\n');
console.log(lines.join('\n'));
console.log(`\nM(0..${rows.length - 1}) = ${out.M.join(', ')}`);
console.log(`sha256 of "n M(n)" lines = ${digest}`);
console.log(fail.length ? `FAILURES:\n${fail.join('\n')}` : 'all internal cross-checks passed');
process.exit(fail.length ? 1 : 0);
