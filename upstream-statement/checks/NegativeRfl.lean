import Consumer.ShimRenamed
import FormalConjectures.ErdosProblems.«36»

/-!
Negative control for `Consumer.ShimDefEq`: the same `rfl` test must FAIL for definitions whose
convention is changed. This file is expected not to compile; it is not part of any library.
Each `example` below should produce exactly one error.
-/

/-- interval `{0, …, 2n}` instead of `{1, …, 2n}` -/
noncomputable def MutInterval (n : ℕ) : ℕ :=
  sInf {Erdos36.MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (0 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/-- `a + b = k` instead of `a - b = k` -/
def MutSum (A B : Finset ℤ) (k : ℤ) : ℕ := ((A.product B).filter <| fun (a, b) => a + b = k).card

/-- `b - a = k` instead of `a - b = k` -/
def MutReversed (A B : Finset ℤ) (k : ℤ) : ℕ := ((A.product B).filter <| fun (a, b) => b - a = k).card

/-- denominator `2 N` instead of `N` -/
noncomputable def MutQuotient (N : ℕ) := (Erdos36.M N : ℝ) / (2 * N)

example : MutInterval = Erdos36.M := rfl
example : MutSum = Erdos36.Overlap := rfl
example : MutReversed = Erdos36.Overlap := rfl
example : MutQuotient = Erdos36.MinOverlapQuotient := rfl
-- positive control inside the same file: this one must be accepted
example : ShimErdos36.M = Erdos36.M := rfl
