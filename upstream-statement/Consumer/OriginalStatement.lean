import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The statement of erdosproblems.com/36, written with Mathlib only

The function `Holds` below encodes the property required of a candidate constant in
[Erdős problem 36](https://www.erdosproblems.com/36). It does not specify the answer.

This file imports four Mathlib files and nothing from Formal Conjectures or from the published
proof, so the three definitions below cannot depend on either. They use finite sets of
integers only: no `sInf`, no `iSup`, no `limsup`.
-/

namespace Erdos36Consumer

open Filter

/-- A partition of `{1, …, 2n}` into two parts of equal size. -/
def Balanced (n : ℕ) (A B : Finset ℤ) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧ A.card = B.card

/-- The property of a constant `c` in the statement of erdosproblems.com/36. -/
def Holds (c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A B : Finset ℤ,
    Disjoint A B → A ∪ B = Finset.Icc (1 : ℤ) (2 * N) → A.card = N → B.card = N →
      ∃ x : ℤ, c * N ≤ (((A ×ˢ B).filter fun p : ℤ × ℤ => p.1 - p.2 = x).card : ℝ)

/-- For every `ε > 0`, every sufficiently large `n` has a partition of `{1, …, 2n}` into two
parts of size `n` in which every signed difference occurs fewer than `(u + ε) n` times. -/
def EventuallyBelow (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ A B : Finset ℤ,
    Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧ A.card = n ∧ B.card = n ∧
      ∀ k : ℤ, (((A ×ˢ B).filter fun p : ℤ × ℤ => p.1 - p.2 = k).card : ℝ) < (u + ε) * n

end Erdos36Consumer
