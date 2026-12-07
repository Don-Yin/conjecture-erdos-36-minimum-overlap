#!/usr/bin/env bash
# Rebuild one checkout of this repository on a fresh Linux machine and recheck it:
# pinned Lean and Mathlib, every module compiled here, the committed axiom report
# reproduced, every module replayed through the kernel, then the checks without Lean,
# and last the same proof against the upstream statement of the problem.
#   EXPECT_SHA=<commit> bash verify.sh <checkout>
set -euo pipefail
die() { echo "::error::$*" >&2; exit 1; }
subject=$(cd "$1" && pwd)
work=$(mktemp -d "${RUNNER_TEMP:-/tmp}/verify.XXXXXX")

[ "$(git -C "$subject" rev-parse HEAD)" = "${EXPECT_SHA:?}" ] || die "the checkout is not at $EXPECT_SHA"
[ -z "$(git -C "$subject" status --porcelain --ignored)" ] || die "the checkout is not pristine"

# The run holds about 12 GiB at its peak. Only GitHub's own disposable Ubuntu image may make
# room, by deleting two preinstalled SDKs it never uses; any other machine stops here.
need=13500
free() { df -Pm "$work" | awk 'NR == 2 { print $4 }'; }
if [ "$(free)" -lt "$need" ]; then
  if [ "${GITHUB_ACTIONS:-}" = true ] && [ "${RUNNER_OS:-}" = Linux ] \
    && [ "${RUNNER_ENVIRONMENT:-}" = github-hosted ] && grep -qx 'ID=ubuntu' /etc/os-release; then
    sudo rm -rf /usr/local/lib/android /usr/share/dotnet
  fi
  [ "$(free)" -ge "$need" ] || die "$need MiB of free disk are needed, $(free) MiB are available"
fi

# Lean, from the release archive pinned by SHA-256.
case $(uname -m) in
  x86_64) archive=lean-4.33.1-linux sum=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 ;;
  aarch64) archive=lean-4.33.1-linux_aarch64 sum=f7353a8b2a8741c84558523e450556f9a1c45e3cafcf54399ce68c6a24c55f07 ;;
  *) die "no pinned Lean archive for $(uname -m)" ;;
esac
[ "$(cat "$subject/lean/lean-toolchain")" = leanprover/lean4:v4.33.1 ] || die "lean/lean-toolchain is not Lean 4.33.1"
curl -fsSL --retry 5 --retry-all-errors -o "$work/lean.tar.zst" \
  "https://github.com/leanprover/lean4/releases/download/v4.33.1/$archive.tar.zst"
echo "$sum  $work/lean.tar.zst" | sha256sum -c -
mkdir "$work/lean"
tar --zstd -xf "$work/lean.tar.zst" -C "$work/lean" --strip-components=1
rm "$work/lean.tar.zst"
export PATH="$work/lean/bin:$PATH"
lean --version

# Mathlib and its dependencies at the commits fixed by the manifest. Their compiled
# files come from the public Mathlib cache, and none may be left to build.
cd "$subject/lean"
echo "1ed5bcf4811bb3821f3a68c64cb0ae0354319b1327d070fc14dbe6acabc61699  lake-manifest.json" | sha256sum -c -
lake exe cache get
lake build --no-build Mathlib

# Every tracked module is compiled in this run, and nothing else is.
git ls-files '*.lean' | sed 's/\.lean$//; s|/|.|g' | LC_ALL=C sort > "$work/modules"
LEAN_NUM_THREADS=1 lake build 2>&1 | tee "$work/build.log"
sed -nE 's#^[^ ]+ \[[0-9]+/[0-9]+\] Built ([^ ]+).*#\1#p' "$work/build.log" | LC_ALL=C sort > "$work/built"
diff "$work/modules" "$work/built" || die "the modules compiled here are not exactly the tracked sources"

# The fresh axiom report is the committed one and names only the three standard axioms.
LEAN_NUM_THREADS=1 lake env lean Audit.lean > "$work/axioms.log"
diff ../docs/verification/axioms.log "$work/axioms.log" || die "the axiom report differs from docs/verification/axioms.log"
standard='(propext|Classical\.choice|Quot\.sound)'
if tr -s '\n ' ' ' < "$work/axioms.log" | grep -oE 'axioms: \[[^]]*\]' | grep -vxE "axioms: \[$standard(, $standard)*\]"; then
  die "the axiom report names an axiom other than propext, Classical.choice, Quot.sound"
fi

# The kernel accepts every module again.
# shellcheck disable=SC2046
LEAN_NUM_THREADS=1 lake env leanchecker -v $(cut -d. -f1 "$work/modules" | LC_ALL=C sort -u) > "$work/kernel.log"
sed 's/^replaying //' "$work/kernel.log" | LC_ALL=C sort > "$work/replayed"
diff "$work/modules" "$work/replayed" || die "the kernel replay did not cover exactly the tracked sources"
sed 's/^replaying //' ../docs/verification/kernel.log | LC_ALL=C sort | diff - "$work/replayed" \
  || die "the replayed modules differ from docs/verification/kernel.log"

# Checks that do not use Lean.
cd "$subject"
export PYTHONDONTWRITEBYTECODE=1 CARGO_TARGET_DIR=$work/target
# Samar's integer verifier with its negative controls; only the timing line may differ.
for pair in certificates/refined.json:witness data/v1.0.0.json:seed data/pr429.json:pr429; do
  python3 scripts/verify.py "${pair%:*}" --negative-controls | grep -v '^Elapsed' > "$work/score.log"
  grep -v '^Elapsed' "docs/verification/${pair#*:}.log" | diff - "$work/score.log" \
    || die "${pair%:*}: the verifier output differs from its receipt"
done
# Integer replay of the search from the v1.0.0 seed.
python3 scripts/search/generate.py "$work/replay"
cmp "$work/replay/refined.json" certificates/refined.json
cmp "$work/replay/audit.json" certificates/audit.json
# Rust: direct integer sums at every lag, and the Lean data file.
rustup toolchain install 1.93.1 --profile minimal --no-self-update
cargo +1.93.1 test --locked --manifest-path scripts/search/Cargo.toml
cargo +1.93.1 run --locked --release --manifest-path scripts/search/Cargo.toml \
  -- "$work/replay/refined.json" "$work/Data.lean"
cmp "$work/Data.lean" lean/Overlap/Data.lean
grep -E '^[0-9a-f]{64}  ' docs/verification/regeneration.log | sha256sum -c -
# Added after v1.1.0: direct sums over all ordered pairs of cells.
if [ -f scripts/recheck-signed-lags.mjs ]; then
  node scripts/recheck-signed-lags.mjs certificates/refined.json | cmp - docs/verification/signed-lags.json
fi
# Added after v1.1.0: pure-stdlib exact checks for the closed-form supplement.
if [ -f certificates/closed-forms/verify.py ]; then
  python3 -B certificates/closed-forms/verify.py --stdlib-only --negative-controls \
    --check-receipt certificates/closed-forms/receipt.json
fi
# Added after v1.1.0: the same proof compiled against the unmodified upstream statement of
# the problem, as a new project outside the checkout. That project compiles every source
# again. Nothing built from the checkout goes there: that build is deleted first. Only the
# Mathlib packages fetched above are handed over, so this machine stores them once.
if [ -f upstream-statement/replay.sh ]; then
  s=$work/statement e=$work/expected
  rm -rf lean/.lake/build
  LEAN_NUM_THREADS=$(nproc) bash upstream-statement/replay.sh "$s" lean/.lake/packages move

  # That script belongs to the tree it checks, so its results are read again here, from
  # the files of this run. Upstream is at its pinned commit and unchanged.
  [ "$(git -C "$s/upstream/fc" rev-parse HEAD)" = ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 ] \
    || die "the upstream statement was not read at its pinned commit"
  [ -z "$(git -C "$s/upstream/fc" status --porcelain)" ] || die "the upstream sources were changed"
  # The sources compiled there are the tracked ones. Three are derived from them by two
  # redirected imports and one renamed namespace; sed repeats that here.
  mkdir "$e"
  cp upstream-statement/Consumer/*.lean "$e"
  sed 's/^import Overlap\.FormalConjecturesDefs$/import FormalConjectures.ErdosProblems.«36»/' \
    lean/Overlap/FormalConjecturesBridge.lean > "$e/BridgeUpstream.lean"
  sed 's/^import Overlap\.FormalConjecturesBridge$/import Consumer.BridgeUpstream/' \
    lean/Audit.lean > "$e/AuditUpstream.lean"
  sed 's/^namespace Erdos36$/namespace ShimErdos36/; s/^end Erdos36$/end ShimErdos36/' \
    lean/Overlap/FormalConjecturesDefs.lean > "$e/ShimRenamed.lean"
  diff -r "$e" "$s/lean/Consumer" && diff -r lean/Overlap "$s/lean/Overlap" \
    && cmp lean/Audit.lean "$s/lean/Audit.lean" \
    && cmp upstream-statement/checks/Accepted.lean "$s/lean/checks/Accepted.lean" \
    || die "the sources compiled against upstream are not the tracked ones"
  # The kernel replayed exactly those sources and the upstream problem module.
  { cat "$work/modules"; for f in "$e"/*.lean; do f=${f##*/}; echo "Consumer.${f%.lean}"; done
    echo FormalConjectures.ErdosProblems.36; } | LC_ALL=C sort > "$work/statement-modules"
  sed -n 's/^replaying //p' "$s/replay.log" | LC_ALL=C tr -cd 'A-Za-z0-9_.\n' | LC_ALL=C sort \
    | diff "$work/statement-modules" - || die "the kernel replay did not cover exactly those sources"
  # What Lean printed in this run: the bound uses the three standard axioms and so no open
  # entry, the four definitions are provided by the upstream module, the bound reaches only
  # them and two auxiliaries generated from them there, and an open upstream entry is
  # recognised as open.
  defs='Erdos36.M, Erdos36.MaxOverlap, Erdos36.MinOverlapQuotient, Erdos36.Overlap'
  printed=$(tr -s '\n ' ' ' < "$s/accepted.log")
  for line in \
    "'Overlap.erdos36_upper' depends on axioms: [propext, Classical.choice, Quot.sound]" \
    'four actual upstream providers; checked axioms of ' \
    "Overlap.erdos36_upper: actual upstream proof dependencies [$defs, Erdos36.Overlap.eq_1, Erdos36.Overlap.match_1]" \
    'negative control: upstream placeholder detected'; do
    case $printed in *"$line"*) ;; *) die "the statement check did not print: $line" ;; esac
  done
fi

[ -z "$(git -C "$subject" status --porcelain)" ] || die "the run changed tracked files"
echo "verified $EXPECT_SHA"
