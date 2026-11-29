#!/usr/bin/env bash
# Compile this checkout's proof against the unmodified upstream statement of Erdős problem 36
# and recheck what the upper bound says there. The proof sources come from the checkout that
# holds this script. No earlier build is read and nothing is written into the checkout.
#   bash upstream-statement/replay.sh <new output directory> [<fetched packages> [move]]
# A packages directory fetched earlier is copied. With `move` it is handed over instead,
# for a machine that is discarded afterwards and should not hold Mathlib twice.
# Needs Git, Node 20 or newer and Lean 4.33.1 (Elan selects it from lean-toolchain).
# Compilation uses one thread unless LEAN_NUM_THREADS says otherwise.
set -euo pipefail
trap 'echo "replay.sh: stopped at line $LINENO" >&2' ERR
# Each test below names its own failure: Bash 3.2 does not stop at a bare false [[ ]].
die() { echo "replay.sh: $*" >&2; exit 1; }
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/.." && pwd)
out=${1:?a new output directory is required}
packages=${2:-}; take=${3:-}
[[ -z $take || ( $take == move && -n $packages ) ]] || die 'after a packages directory, the only option is: move'
if [[ -n $packages ]]; then packages=$(cd "$packages" && pwd -P); fi
# Upstream pins: the Formal Conjectures commit and the Git blob of its problem file.
fc=ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8
blob=e614fbbefb47f192e7411a9d0152f9b48d9079bd
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}

mkdir "$out"; cd "$out"; out=$(pwd -P)
case $out/ in "$(cd "$repo" && pwd -P)"/*) cd /; rmdir "$out"; die 'the output directory must be outside the checkout' ;; esac
mkdir -p upstream/fc
# Fetch just the pinned upstream history. Do not patch the problem module, including its open entries.
git -C upstream/fc init -q
git -C upstream/fc fetch -q --depth=1 https://github.com/google-deepmind/formal-conjectures.git "$fc"
git -C upstream/fc checkout -q --detach FETCH_HEAD
[[ $(git -C upstream/fc rev-parse HEAD) == "$fc" ]] || die 'upstream is not at its pinned commit'
[[ $(git -C upstream/fc rev-parse 'HEAD:FormalConjectures/ErdosProblems/36.lean') == "$blob" ]] || die 'the upstream problem file is not the pinned one'

# A fresh direct consumer, not a build that substitutes a copy of the upstream definitions:
# the proof sources of this checkout, the statement checks, and nothing compiled.
mkdir lean; cd lean
cp -R "$repo/lean/Overlap" Overlap
cp "$repo/lean/Audit.lean" "$repo/lean/lean-toolchain" .
cp -R "$src/Consumer" "$src/checks" .
cp "$src/lakefile.toml" "$src/lake-manifest.json" .
node - "$repo/lean/lake-manifest.json" <<'NODE'
const fs = require('node:fs');
function derive(src, dst, edits) {
  let text=fs.readFileSync(src, 'utf8');
  for (const [a,b] of edits) { if (text.split(a).length!==2) throw Error('expected one '+a); text=text.replace(a,b); }
  fs.writeFileSync(dst,text,{flag:'wx'});
}
derive('Overlap/FormalConjecturesBridge.lean','Consumer/BridgeUpstream.lean', [['import Overlap.FormalConjecturesDefs\n','import FormalConjectures.ErdosProblems.«36»\n']]);
derive('Audit.lean','Consumer/AuditUpstream.lean', [['import Overlap.FormalConjecturesBridge\n','import Consumer.BridgeUpstream\n']]);
derive('Overlap/FormalConjecturesDefs.lean','Consumer/ShimRenamed.lean', [['namespace Erdos36\n','namespace ShimErdos36\n'],['end Erdos36\n','end ShimErdos36\n']]);
for (const f of fs.readdirSync('Consumer')) {
  const s=fs.readFileSync('Consumer/'+f,'utf8').replace(/\/-[\s\S]*?-\/|--[^\n]*/g,'');
  if(/\b(sorry|admit|native_decide|axiom|implemented_by|unsafe|extern)\b/.test(s)) throw Error('unapproved proof source: '+f);
}
// One set of dependency commits: this lockfile, the proof's own, and upstream's own.
const locked = (file) => JSON.parse(fs.readFileSync(file, 'utf8')).packages;
const here = locked('lake-manifest.json'), proof = locked(process.argv[2]), upstream = locked('../upstream/fc/lake-manifest.json');
const git = here.filter((p) => p.type === 'git'), local = here.filter((p) => p.type !== 'git');
if (JSON.stringify(git) !== JSON.stringify(proof)) throw Error('dependency commits differ from lean/lake-manifest.json');
if (local.length !== 1 || local[0].name !== 'formal_conjectures' || local[0].dir !== '../upstream/fc') throw Error('unexpected local dependency');
if (upstream.length !== git.length || !upstream.every((p) => git.some((q) => q.name === p.name && q.rev === p.rev))) throw Error('dependency commits differ from the upstream lockfile');
NODE

# Mathlib and its dependencies at the locked commits. Their compiled files come from the
# public Mathlib cache, or from a packages directory fetched earlier; none may be left to build.
if [[ -n $packages ]]; then
  mkdir .lake
  if [[ $take == move ]]; then mv "$packages" .lake/packages
  elif [[ $(uname -s) == Darwin ]]; then cp -cR "$packages" .lake/packages
  else cp -a --reflink=auto "$packages" .lake/packages; fi
else
  lake exe cache get
fi
lake build --no-build Mathlib || die 'these packages do not hold all of Mathlib, compiled'

node checks/text-compare.mjs Overlap/FormalConjecturesDefs.lean ../upstream/fc/FormalConjectures/ErdosProblems/36.lean > ../definition-text.log
lake build Consumer Audit 2>&1 | tee ../build.log
cmp "$src/lake-manifest.json" lake-manifest.json
[[ -z $(git -C ../upstream/fc status --porcelain) ]] || die 'the build changed the upstream sources'
lake env lean checks/Accepted.lean | tee ../accepted.log
diff "$repo/docs/verification/upstream-statement.log" ../accepted.log
if lake env lean checks/NegativeRfl.lean > ../negative.log 2>&1; then die 'false equality accepted'; fi
errors=$(grep -E '^checks/NegativeRfl.lean:[0-9]+:[0-9]+: error' ../negative.log | cut -d: -f2 | tr '\n' ' ')
[[ $errors == '26 27 28 29 ' ]] || die "unexpected errors in the negative control, at lines: $errors"
# Always one thread here: side by side, the replays need several times the memory.
LEAN_NUM_THREADS=1 lake env leanchecker -v Consumer FormalConjectures Overlap Audit 2>&1 | tee ../replay.log
{ find Consumer Overlap -name '*.lean'; printf '%s\n' Audit.lean FormalConjectures/ErdosProblems/36.lean; } | sed 's/\.lean$//; s|/|.|g' | LC_ALL=C sort > ../modules
sed -n 's/^replaying //p' ../replay.log | LC_ALL=C tr -cd 'A-Za-z0-9_.\n' | LC_ALL=C sort | diff ../modules -
node checks/exhaust.mjs 9 15 > ../exhaust.log
node -e 'const v=require("./checks/exhaust-result.json");if(v.canonicalSha256!=="05ecdd4082653e1af26797c3553c35a591378f85b27517705b948882fe32c1c8"||v.failures.length)throw Error("exhaustive control mismatch"); console.log("M(0..15): "+v.M.join(", "))'
printf 'kernel-replayed %s modules (published project, supplement and upstream problem 36); four erroneous definitions rejected\n' "$(wc -l < ../modules | tr -d ' ')"
grep -E 'checked axioms of|^negative control:|^.*optimal_constant_original.*depends on axioms' ../accepted.log
