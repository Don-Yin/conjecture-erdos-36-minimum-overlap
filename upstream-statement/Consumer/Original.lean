import Consumer.Statement

/-!
# The statement of erdosproblems.com/36, in its own quantifiers

`Holds c` is the finite-set property of [Erdős problem 36](https://www.erdosproblems.com/36). It is defined in `Consumer.OriginalStatement`, which imports
Mathlib only, so it uses none of the upstream definitions, no `sInf`, no `iSup` and no
`limsup`. The theorems here connect it to the upstream sequence and to the published bound.
-/

namespace Erdos36Consumer

open Filter Topology

/-- For one positive `N`, the property is a lower bound on the upstream quotient. -/
theorem holds_at_iff {N : ℕ} (hN : 0 < N) (c : ℝ) :
    (∀ A B : Finset ℤ,
      Disjoint A B → A ∪ B = Finset.Icc (1 : ℤ) (2 * N) → A.card = N → B.card = N →
        ∃ x : ℤ, c * N ≤ (((A ×ˢ B).filter fun p : ℤ × ℤ => p.1 - p.2 = x).card : ℝ)) ↔
      c ≤ Erdos36.MinOverlapQuotient N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Erdos36.MinOverlapQuotient
  rw [le_div_iff₀ hN']
  constructor
  · intro h
    obtain ⟨A, B, hb, hM⟩ := M_attained N
    obtain ⟨x, hx⟩ := h A B hb.1 hb.2.1 hb.card.1 hb.card.2
    refine hx.trans ?_
    rw [← overlap_def]
    exact_mod_cast hM ▸ overlap_le_maxOverlap A B x
  · intro h A B hd hu hA hB
    have hb : Balanced N A B := ⟨hd, hu, hA.trans hB.symm⟩
    obtain ⟨x, hx⟩ := exists_overlap_eq_maxOverlap A B
    refine ⟨x, h.trans ?_⟩
    rw [← overlap_def]
    exact_mod_cast hx ▸ M_le_maxOverlap hb

theorem holds_iff (c : ℝ) :
    Holds c ↔ ∀ᶠ N : ℕ in atTop, c ≤ Erdos36.MinOverlapQuotient N := by
  unfold Holds
  constructor
  · intro h
    filter_upwards [h, eventually_gt_atTop 0] with N hN hpos
    exact (holds_at_iff hpos c).mp hN
  · intro h
    filter_upwards [h, eventually_gt_atTop 0] with N hN hpos
    exact (holds_at_iff hpos c).mpr hN

/-- The published bound in the original wording: no constant above the fraction holds. -/
theorem holds_le_U {c : ℝ} (h : Holds c) : c ≤ 336183371864678965 / 882705526964617216 := by
  change c ≤ U
  by_contra hc
  have hc' : U < c := not_le.mp hc
  have h1 := (holds_iff c).mp h
  have h2 := (limsup_le_iff_eventually U).mp limsup_le_U (c - U) (by linarith)
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  linarith

/-- The trivial lower bound in the original wording: `1/4` holds, so the set is not empty. -/
theorem holds_quarter : Holds (1 / 4) := by
  rw [holds_iff]
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (quarter_lt_quotient hN).le

/-- The limit of the upstream quotient itself holds. -/
theorem holds_continuousConstant : Holds Overlap.continuousConstant := by
  rw [holds_iff]
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := Overlap.continuousConstant_le_minimumOverlap_div N hN
  rw [Overlap.minimumOverlap_eq_erdos36] at h
  exact h

theorem le_continuousConstant_of_holds {c : ℝ} (h : Holds c) :
    c ≤ Overlap.continuousConstant :=
  ge_of_tendsto tendsto_continuousConstant ((holds_iff c).mp h)

/-- The constants that hold are exactly those up to the limit. -/
theorem holds_iff_le (c : ℝ) : Holds c ↔ c ≤ Overlap.continuousConstant := by
  refine ⟨le_continuousConstant_of_holds, fun hc => ?_⟩
  have h := (holds_iff _).mp holds_continuousConstant
  exact (holds_iff c).mpr (h.mono fun _ hN => hc.trans hN)

/-- The optimal constant of the original statement exists. It is the limit of the upstream
`MinOverlapQuotient`, it is at least `1/4`, and it is at most the published fraction. Its
value is not determined here. -/
theorem optimal_constant :
    ∃ c₀ : ℝ, IsGreatest {c : ℝ | Holds c} c₀ ∧
      Tendsto Erdos36.MinOverlapQuotient atTop (𝓝 c₀) ∧ (1 : ℝ) / 4 ≤ c₀ ∧
      c₀ ≤ 336183371864678965 / 882705526964617216 :=
  ⟨Overlap.continuousConstant,
    ⟨holds_continuousConstant, fun _ h => le_continuousConstant_of_holds h⟩,
    tendsto_continuousConstant, quarter_le_continuousConstant, continuousConstant_le_U⟩

/-- The same result without the upstream sequence in the statement: among the constants for
which the original property holds there is a largest one, between `1/4` and the fraction. -/
theorem optimal_constant_original :
    ∃ c₀ : ℝ, IsGreatest {c : ℝ | Holds c} c₀ ∧ (1 : ℝ) / 4 ≤ c₀ ∧
      c₀ ≤ 336183371864678965 / 882705526964617216 :=
  let ⟨c₀, h, _, hlo, hhi⟩ := optimal_constant
  ⟨c₀, h, hlo, hhi⟩

end Erdos36Consumer
