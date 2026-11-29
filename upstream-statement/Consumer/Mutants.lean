import Consumer.Statement

/-!
# Kernel-checked controls for the convention of the upstream definitions

Each "mutant" is a nearby reading of the problem that would make the published upper bound
empty or would change the constant. The theorems show which reading the upstream definitions
take, and that the nearby readings are different statements.
-/

namespace Erdos36Consumer

open Filter

/- ## Sign, order and origin of the differences -/

/-- The counted difference is `a - b`, with `a` taken from the first set. -/
theorem sign_convention :
    Erdos36.Overlap {1} {2} (-1) = 1 ∧ Erdos36.Overlap {1} {2} 1 = 0 ∧
    Erdos36.Overlap {2} {1} 1 = 1 ∧ Erdos36.Overlap {2} {1} (-1) = 0 := by decide

/-- Exchanging the two classes reflects the shift. -/
theorem overlap_swap (A B : Finset ℤ) (k : ℤ) :
    Erdos36.Overlap A B k = Erdos36.Overlap B A (-k) := by
  rw [overlap_def, overlap_def]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
    (fun q hq => ?_)
  · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, ?_⟩
    show p.2 - p.1 = -k
    omega
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb, ha⟩ := Finset.mem_product.mp hm
    refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, rfl⟩
    show q.2 - q.1 = k
    omega

/-- The maximum over all signed shifts does not depend on the order of the two classes. -/
theorem maxOverlap_swap (A B : Finset ℤ) : Erdos36.MaxOverlap A B = Erdos36.MaxOverlap B A := by
  apply le_antisymm
  · rw [maxOverlap_le_iff]
    intro k
    rw [overlap_swap]
    exact overlap_le_maxOverlap B A (-k)
  · rw [maxOverlap_le_iff]
    intro k
    rw [overlap_swap]
    exact overlap_le_maxOverlap A B (-k)

/-- Moving both classes by the same integer changes no count: the origin of the labels is free. -/
theorem overlap_translate (A B : Finset ℤ) (t k : ℤ) :
    Erdos36.Overlap (A.image (· + t)) (B.image (· + t)) k = Erdos36.Overlap A B k := by
  rw [overlap_def, overlap_def]
  symm
  refine Finset.card_bij (fun p _ => (p.1 + t, p.2 + t)) (fun p hp => ?_) (fun p _ q _ h => ?_)
    (fun q hq => ?_)
  · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩, ?_⟩
    show p.1 + t - (p.2 + t) = k
    omega
  · have h1 : p.1 + t = q.1 + t := congrArg Prod.fst h
    have h2 : p.2 + t = q.2 + t := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
    obtain ⟨a, ha, hqa⟩ := Finset.mem_image.mp h1
    obtain ⟨b, hb, hqb⟩ := Finset.mem_image.mp h2
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩,
      Prod.ext hqa hqb⟩
    show a - b = k
    have hqa' : a + t = q.1 := hqa
    have hqb' : b + t = q.2 := hqb
    omega

/- ## Mutants that would make the bound empty -/

/-- Mutant "only shifts `k ≥ 0`": the minimum over balanced splittings would be `0` for all `n`. -/
theorem mutant_nonneg_shifts (n : ℕ) :
    ∃ A B : Finset ℤ, Balanced n A B ∧ ∀ k : ℤ, 0 ≤ k → Erdos36.Overlap A B k = 0 := by
  refine ⟨_, _, balanced_halves n, fun k hk => ?_⟩
  rw [overlap_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  rw [Finset.mem_Icc] at ha hb
  omega

/-- Mutant "maximum over shifts of the minimum over splittings": it would be `0` for all `n`. -/
theorem mutant_swapped_order (n : ℕ) (k : ℤ) :
    ∃ A B : Finset ℤ, Balanced n A B ∧ Erdos36.Overlap A B k = 0 := by
  obtain ⟨A, B, hb, h0⟩ := mutant_nonneg_shifts n
  rcases le_total 0 k with hk | hk
  · exact ⟨A, B, hb, h0 k hk⟩
  · exact ⟨B, A, hb.symm, by rw [overlap_swap]; exact h0 (-k) (by omega)⟩

/-- Mutant "interval `{0, …, 2n}`": there is no balanced splitting, and Lean's `sInf ∅ = 0`
would make every upper bound true. -/
theorem mutant_odd_interval (n : ℕ) :
    sInf {m : ℕ | ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc (0 : ℤ) (2 * n) ∧
      A.card = B.card ∧ Erdos36.MaxOverlap A B = m} = 0 := by
  have hempty : {m : ℕ | ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc (0 : ℤ) (2 * n) ∧
      A.card = B.card ∧ Erdos36.MaxOverlap A B = m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, B, hd, hu, hc, -⟩
    have hsum := Finset.card_union_of_disjoint hd
    rw [hu, Int.card_Icc] at hsum
    omega
  rw [hempty, Nat.sInf_empty]

/-- Mutant "no equal-size condition": an empty class gives `0`. -/
theorem mutant_unbalanced (n : ℕ) :
    ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧
      Erdos36.MaxOverlap A B = 0 := by
  refine ⟨∅, Finset.Icc 1 (2 * n), Finset.disjoint_empty_left _, Finset.empty_union _, ?_⟩
  apply Nat.le_zero.mp
  rw [maxOverlap_le_iff]
  intro k
  simpa using overlap_le_card_left ∅ (Finset.Icc (1 : ℤ) (2 * n)) k

/- ## Exact small values: minimum of maxima, and the denominator -/

/-- `M 0` by the edge-case proof; `M 1`, …, `M 5` are upstream's own kernel tests. -/
theorem M_small :
    Erdos36.M 0 = 0 ∧ Erdos36.M 1 = 1 ∧ Erdos36.M 2 = 1 ∧ Erdos36.M 3 = 2 ∧
    Erdos36.M 4 = 2 ∧ Erdos36.M 5 = 3 :=
  ⟨M_zero, Erdos36.M_one, Erdos36.M_two, Erdos36.M_three, Erdos36.M_four, Erdos36.M_five⟩

/-- The quotient divides by `n`, half the size of the ground set `{1, …, 2n}`. -/
theorem quotient_small :
    Erdos36.MinOverlapQuotient 0 = 0 ∧ Erdos36.MinOverlapQuotient 1 = 1 ∧
    Erdos36.MinOverlapQuotient 2 = 1 / 2 ∧ Erdos36.MinOverlapQuotient 3 = 2 / 3 ∧
    Erdos36.MinOverlapQuotient 4 = 1 / 2 ∧ Erdos36.MinOverlapQuotient 5 = 3 / 5 := by
  refine ⟨minOverlapQuotient_zero, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Erdos36.MinOverlapQuotient, Erdos36.M_one, Erdos36.M_two, Erdos36.M_three,
      Erdos36.M_four, Erdos36.M_five] <;> norm_num

/-- The project's zero-based minimum has the same values, through the bridge. -/
theorem minimumOverlap_small :
    Overlap.minimumOverlap 0 = 0 ∧ Overlap.minimumOverlap 1 = 1 ∧ Overlap.minimumOverlap 2 = 1 ∧
    Overlap.minimumOverlap 3 = 2 ∧ Overlap.minimumOverlap 4 = 2 ∧ Overlap.minimumOverlap 5 = 3 := by
  simp only [Overlap.minimumOverlap_eq_erdos36]
  exact M_small

/-- The mutants take different values already at `n = 1`: both `0`, against `M 1 = 1`. -/
theorem mutants_differ_at_one :
    Erdos36.M 1 = 1 ∧
    (∃ A B : Finset ℤ, Balanced 1 A B ∧ ∀ k : ℤ, 0 ≤ k → Erdos36.Overlap A B k = 0) ∧
    (∀ k : ℤ, ∃ A B : Finset ℤ, Balanced 1 A B ∧ Erdos36.Overlap A B k = 0) :=
  ⟨Erdos36.M_one, mutant_nonneg_shifts 1, mutant_swapped_order 1⟩

end Erdos36Consumer
