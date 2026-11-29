// Byte comparison of the four definitions (doc comment + declaration) in the published shim
// and in the immutable upstream file.
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const [shimPath, upPath] = process.argv.slice(2);
const sha = (s) => createHash('sha256').update(s).digest('hex');
const names = ['Overlap', 'MaxOverlap', 'M', 'MinOverlapQuotient'];
function block(src, name) {
  const lines = src.split('\n');
  const re = new RegExp(`^(noncomputable )?def ${name} `);
  const at = lines.findIndex((l) => re.test(l));
  if (at < 0) throw new Error(`no def ${name}`);
  let start = at; // include the doc comment that ends right above
  if (lines[at - 1].trim() === '-/') { start = at - 1; while (!lines[start].startsWith('/--')) start--; }
  let end = at + 1; // the body runs until the first blank line
  while (end < lines.length && lines[end].trim() !== '') end++;
  return lines.slice(start, end).join('\n') + '\n';
}
const shim = readFileSync(shimPath, 'utf8'), up = readFileSync(upPath, 'utf8');
console.log(`shim     ${sha(shim)}  ${shimPath}`);
console.log(`upstream ${sha(up)}  ${upPath}`);
let ok = true;
for (const n of names) {
  const a = block(shim, n), b = block(up, n);
  const same = a === b;
  ok &&= same;
  console.log(`${same ? 'IDENTICAL' : 'DIFFERENT'}  def ${n}: ${a.split('\n').length - 1} lines, sha256 ${sha(a)}${same ? '' : ' vs ' + sha(b)}`);
}
// what else differs: the header that decides how the text is elaborated
const header = (s) => s.split('\n').filter((l) => /^(module|(public )?(meta )?import |@\[expose\]|open |namespace |end )/.test(l));
console.log('\nshim header lines    :', JSON.stringify(header(shim)));
console.log('upstream header lines:', JSON.stringify(header(up)));
const others = up.split('\n').filter((l) => /^(private |noncomputable )?(def|theorem|lemma) /.test(l) || /^theorem /.test(l)).length;
console.log(`\nupstream declarations (def/theorem/lemma lines): ${others}; of which copied into the shim: ${names.length}`);
process.exit(ok ? 0 : 1);
