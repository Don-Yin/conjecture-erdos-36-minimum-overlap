// Independent integer sum over ordered cell pairs. No FFT, packing or stored lag table.
// Run: node scripts/recheck-signed-lags.mjs certificates/refined.json
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

function lagSums(values, D) {
  const h = values.map(BigInt), g = h.map(x => D - x), n = h.length;
  const c = Array(2 * n - 1).fill(0n);
  for (let i = 0; i < n; ++i) {
    if (h[i] === 0n) continue;
    for (let j = 0; j < n; ++j) c[i - j + n - 1] += h[i] * g[j];
  }
  return c;
}
function fraction(x, y) {
  let a = x < 0n ? -x : x, b = y;
  while (b) [a, b] = [b, a % b];
  return `${x / a}/${y / a}`;
}

// Reversing these two hand examples must change the sign, not just the maximum.
assert.deepEqual(lagSums([1, 0], 1n), [1n, 0n, 0n]);
assert.deepEqual(lagSums([0, 1], 1n), [0n, 0n, 1n]);
assert.deepEqual(lagSums([1, 1], 2n), [1n, 2n, 1n]);
const file = process.argv[2] ?? 'certificates/refined.json';
let input;
try { input = JSON.parse(readFileSync(file, 'utf8')); }
catch (cause) { throw new Error(`Cannot read a JSON certificate from ${file}`, { cause }); }
const { N, denominator, values } = input;
assert(Number.isSafeInteger(N) && N > 0 && Number.isSafeInteger(denominator) && denominator > 0);
assert(Array.isArray(values) && values.length === N && values.every(x => Number.isSafeInteger(x) && x >= 0 && x <= denominator));
const n = BigInt(N), d = BigInt(denominator), mass = values.reduce((s, x) => s + BigInt(x), 0n);
assert.equal(2n * mass, n * d, 'each profile must have integral one');
const c = lagSums(values, d), maximum = c.reduce((a, b) => a > b ? a : b);
assert.equal(c.reduce((a, b) => a + b, 0n), mass * (n * d - mass));
const hash = createHash('sha256'), lags = [];
for (let i = 0; i < c.length; ++i) {
  const k = i - (N - 1);
  hash.update(`${k} ${c[i]}\n`);
  if (c[i] === maximum) lags.push(k);
}
const peak = fraction(2n * maximum, n * d * d);
// Only now compare the independently obtained fraction with the certificate's claim, if present.
if (Object.hasOwn(input, 'exact_upper_bound')) {
  assert.equal(peak, `${input.exact_upper_bound.numerator}/${input.exact_upper_bound.denominator}`);
}
console.log(JSON.stringify({ cells: N, lags_checked: c.length, signed_lags_at_maximum: lags,
  shifts_at_maximum: lags.map(k => fraction(2n * BigInt(k), n)), integer_maximum: String(maximum),
  normalized_peak: peak, all_signed_sums_sha256: hash.digest('hex') }, null, 2));
