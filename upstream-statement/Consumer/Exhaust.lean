import FormalConjectures.ErdosProblems.«36»

/-!
# Running the upstream `Erdos36.Overlap` on every balanced splitting

This is an executable control, not a proof: the compiled upstream function `Erdos36.Overlap`
is evaluated on every balanced splitting of `{1, …, 2n}` for `n ≤ 7`. It ties the independent
enumeration in `checks/exhaust.mjs` to the upstream function itself. A wrong value is a
compile error.
-/

namespace Erdos36Consumer.Exhaust

/-- All balanced splittings `(A, B)` of `{1, …, 2n}`, one for each `n`-element subset `A`. -/
def splittings (n : ℕ) : List (Finset ℤ × Finset ℤ) :=
  let ground : List ℤ := (List.range (2 * n)).map fun i => (i : ℤ) + 1
  (ground.sublistsLen n).map fun l => (l.toFinset, ground.toFinset \ l.toFinset)

/-- The shifts `-2n, …, 2n`. Every count outside this window is zero. -/
def window (n : ℕ) : List ℤ := (List.range (4 * n + 1)).map fun i => (i : ℤ) - 2 * n

/-- Minimum over splittings of the maximum over signed shifts: the upstream order. -/
def minMax (n : ℕ) : ℕ :=
  ((splittings n).map fun p =>
    ((window n).map fun k => Erdos36.Overlap p.1 p.2 k).foldl max 0).foldl min n

/-- Mutant: only shifts `k ≥ 0`. -/
def minMaxNonneg (n : ℕ) : ℕ :=
  ((splittings n).map fun p =>
    (((window n).filter (0 ≤ ·)).map fun k => Erdos36.Overlap p.1 p.2 k).foldl max 0).foldl min n

/-- Mutant: maximum over shifts of the minimum over splittings. -/
def maxMin (n : ℕ) : ℕ :=
  ((window n).map fun k =>
    ((splittings n).map fun p => Erdos36.Overlap p.1 p.2 k).foldl min n).foldl max 0

/-- Mutant: unordered differences, `|a - b| = d` with `d ≥ 1`. -/
def minMaxAbs (n : ℕ) : ℕ :=
  ((splittings n).map fun p =>
    ((List.range (2 * n + 1)).map fun d =>
      if d = 0 then 0 else Erdos36.Overlap p.1 p.2 d + Erdos36.Overlap p.1 p.2 (-(d : ℤ))).foldl max 0).foldl min (2 * n)

#eval show IO Unit from do
  let counts := (List.range 8).map fun n => (splittings n).length
  unless counts == [1, 2, 6, 20, 70, 252, 924, 3432] do
    throw <| IO.userError s!"unexpected numbers of splittings {counts}"
  let got := (List.range 8).map minMax
  unless got == [0, 1, 1, 2, 2, 3, 3, 3] do throw <| IO.userError s!"unexpected M values {got}"
  IO.println s!"upstream Erdos36.Overlap, all balanced splittings: C(2n,n) = {counts}"
  IO.println s!"min over splittings of max over signed shifts, n = 0..7: {got}"

#eval show IO Unit from do
  let nonneg := (List.range 7).map minMaxNonneg
  let swapped := (List.range 7).map maxMin
  let abs := (List.range 7).map minMaxAbs
  unless nonneg == [0, 0, 0, 0, 0, 0, 0] do throw <| IO.userError s!"unexpected {nonneg}"
  unless swapped == [0, 0, 0, 0, 0, 0, 0] do throw <| IO.userError s!"unexpected {swapped}"
  unless abs == [0, 1, 2, 3, 3, 4, 4] do throw <| IO.userError s!"unexpected {abs}"
  IO.println s!"mutant, shifts k ≥ 0 only, n = 0..6: {nonneg}"
  IO.println s!"mutant, max over shifts of min over splittings, n = 0..6: {swapped}"
  IO.println s!"mutant, unordered |a - b|, n = 0..6: {abs}"

end Erdos36Consumer.Exhaust
