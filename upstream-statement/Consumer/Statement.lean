import Consumer.AuditUpstream
import Consumer.OriginalStatement

/-!
# Consumer theorems against the unmodified upstream Erdős 36 module

Everything here is stated with the four definitions of
`FormalConjectures/ErdosProblems/36.lean` at google-deepmind/formal-conjectures
`ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`, imported as the real upstream module.
The shim `Overlap.FormalConjecturesDefs` is not imported anywhere below this file.

Sections 1 and 2 use only the upstream definitions (no certificate, no analytic proof).
`Balanced`, `Holds` and `EventuallyBelow` come from `Consumer.OriginalStatement`, a file that
imports Mathlib only.
Section 3 uses the published proof through `Consumer.BridgeUpstream`, which is the published
bridge with its single shim import replaced by the upstream module.
-/

namespace Erdos36Consumer

open Filter Topology

/- ## 1. The upstream definitions without junk values -/

/-- `Erdos36.Overlap` counts ordered pairs `(a, b) ∈ A × B` with the signed difference `a - b = k`. -/
theorem overlap_def (A B : Finset ℤ) (k : ℤ) :
    Erdos36.Overlap A B k = ((A ×ˢ B).filter fun p : ℤ × ℤ => p.1 - p.2 = k).card := by
  rw [Erdos36.Overlap, Finset.product_eq_sprod]

theorem overlap_le_card_left (A B : Finset ℤ) (k : ℤ) : Erdos36.Overlap A B k ≤ A.card := by
  rw [overlap_def]
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact Prod.ext h (by omega)

/-- The supremum in `Erdos36.MaxOverlap` is over a bounded set of naturals. -/
theorem bddAbove_range_overlap (A B : Finset ℤ) :
    BddAbove (Set.range (Erdos36.Overlap A B)) :=
  ⟨A.card, by rintro _ ⟨k, rfl⟩; exact overlap_le_card_left A B k⟩

theorem overlap_le_maxOverlap (A B : Finset ℤ) (k : ℤ) :
    Erdos36.Overlap A B k ≤ Erdos36.MaxOverlap A B := by
  unfold Erdos36.MaxOverlap
  exact le_ciSup (bddAbove_range_overlap A B) k

theorem maxOverlap_le_iff (A B : Finset ℤ) (m : ℕ) :
    Erdos36.MaxOverlap A B ≤ m ↔ ∀ k : ℤ, Erdos36.Overlap A B k ≤ m := by
  unfold Erdos36.MaxOverlap
  exact ciSup_le_iff (bddAbove_range_overlap A B)

/-- The maximum is attained at some integer shift. -/
theorem exists_overlap_eq_maxOverlap (A B : Finset ℤ) :
    ∃ k : ℤ, Erdos36.Overlap A B k = Erdos36.MaxOverlap A B := by
  unfold Erdos36.MaxOverlap
  exact Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_overlap A B)

/- `Balanced n A B` (from `Consumer.OriginalStatement`) is the conjunction of the three side
conditions under the infimum of `Erdos36.M n`. -/

/-- The lower and upper halves of `{1, …, 2n}`. -/
theorem balanced_halves (n : ℕ) :
    Balanced n (Finset.Icc (1 : ℤ) n) (Finset.Icc ((n : ℤ) + 1) (2 * n)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · simp only [Int.card_Icc]
    omega

theorem Balanced.symm {n : ℕ} {A B : Finset ℤ} (h : Balanced n A B) : Balanced n B A :=
  ⟨h.1.symm, by rw [Finset.union_comm]; exact h.2.1, h.2.2.symm⟩

/-- Each class has `n` elements: the quotient divides by the size of one class. -/
theorem Balanced.card {n : ℕ} {A B : Finset ℤ} (h : Balanced n A B) :
    A.card = n ∧ B.card = n := by
  obtain ⟨hd, hu, hc⟩ := h
  have hsum := Finset.card_union_of_disjoint hd
  rw [hu, Int.card_Icc] at hsum
  omega

theorem M_le_maxOverlap {n : ℕ} {A B : Finset ℤ} (h : Balanced n A B) :
    Erdos36.M n ≤ Erdos36.MaxOverlap A B :=
  Nat.sInf_le ⟨A, B, h.1, h.2.1, h.2.2, rfl⟩

/-- The infimum in `Erdos36.M n` is over a nonempty set and is attained. -/
theorem M_attained (n : ℕ) :
    ∃ A B : Finset ℤ, Balanced n A B ∧ Erdos36.MaxOverlap A B = Erdos36.M n := by
  obtain ⟨hd₀, hu₀, hc₀⟩ := balanced_halves n
  have hmem : Erdos36.M n ∈ _ := Nat.sInf_mem ⟨_, _, _, hd₀, hu₀, hc₀, rfl⟩
  obtain ⟨A, B, hd, hu, hc, h⟩ := hmem
  exact ⟨A, B, ⟨hd, hu, hc⟩, h⟩

/-- `M n ≤ m` says exactly: some balanced splitting has every signed count at most `m`. -/
theorem M_le_iff (n m : ℕ) :
    Erdos36.M n ≤ m ↔ ∃ A B : Finset ℤ, Balanced n A B ∧ ∀ k : ℤ, Erdos36.Overlap A B k ≤ m := by
  constructor
  · intro h
    obtain ⟨A, B, hb, hM⟩ := M_attained n
    exact ⟨A, B, hb, fun k => (overlap_le_maxOverlap A B k).trans (hM ▸ h)⟩
  · rintro ⟨A, B, hb, hk⟩
    exact (M_le_maxOverlap hb).trans ((maxOverlap_le_iff A B m).mpr hk)

/-- `m ≤ M n` says exactly: every balanced splitting has a signed count at least `m`. -/
theorem le_M_iff (n m : ℕ) :
    m ≤ Erdos36.M n ↔ ∀ A B : Finset ℤ, Balanced n A B → ∃ k : ℤ, m ≤ Erdos36.Overlap A B k := by
  constructor
  · intro h A B hb
    obtain ⟨k, hk⟩ := exists_overlap_eq_maxOverlap A B
    exact ⟨k, hk ▸ h.trans (M_le_maxOverlap hb)⟩
  · intro h
    obtain ⟨A, B, hb, hM⟩ := M_attained n
    obtain ⟨k, hk⟩ := h A B hb
    exact hM ▸ hk.trans (overlap_le_maxOverlap A B k)

/- ## 2. Edge case, size bounds and non-degeneracy -/

theorem M_le_self (n : ℕ) : Erdos36.M n ≤ n := by
  refine (M_le_iff n n).mpr ⟨_, _, balanced_halves n, fun k => ?_⟩
  have h1 := (balanced_halves n).card.1
  have h2 := overlap_le_card_left (Finset.Icc (1 : ℤ) n) (Finset.Icc ((n : ℤ) + 1) (2 * n)) k
  omega

/-- The empty splitting is the only one for `n = 0`; its maximum overlap is `0`. -/
theorem M_zero : Erdos36.M 0 = 0 := Nat.le_zero.mp (M_le_self 0)

/-- Lean's `x / 0 = 0` makes the quotient `0` at `n = 0`; `atTop` never looks at it. -/
theorem minOverlapQuotient_zero : Erdos36.MinOverlapQuotient 0 = 0 := by
  simp [Erdos36.MinOverlapQuotient]

/-- Pigeonhole: the `n * n` pairs have their differences among `4 n - 1` integers. -/
theorem sq_le_mul_maxOverlap {n : ℕ} {A B : Finset ℤ} (h : Balanced n A B) :
    n * n ≤ (4 * n - 1) * Erdos36.MaxOverlap A B := by
  obtain ⟨hA, hB⟩ := h.card
  have hsub : ∀ x ∈ A ∪ B, 1 ≤ x ∧ x ≤ 2 * (n : ℤ) := by
    intro x hx
    rw [h.2.1] at hx
    simpa only [Finset.mem_Icc] using hx
  have hmaps : ∀ p ∈ A ×ˢ B,
      p.1 - p.2 ∈ Finset.Icc (-(2 * (n : ℤ) - 1)) (2 * (n : ℤ) - 1) := by
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have h1 := hsub p.1 (Finset.mem_union_left _ ha)
    have h2 := hsub p.2 (Finset.mem_union_right _ hb)
    rw [Finset.mem_Icc]
    omega
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_product, hA, hB] at hcard
  calc n * n
      = ∑ k ∈ Finset.Icc (-(2 * (n : ℤ) - 1)) (2 * (n : ℤ) - 1), Erdos36.Overlap A B k := by
        rw [hcard]
        exact Finset.sum_congr rfl fun k _ => (overlap_def A B k).symm
    _ ≤ ∑ _k ∈ Finset.Icc (-(2 * (n : ℤ) - 1)) (2 * (n : ℤ) - 1), Erdos36.MaxOverlap A B :=
        Finset.sum_le_sum fun k _ => overlap_le_maxOverlap A B k
    _ = (4 * n - 1) * Erdos36.MaxOverlap A B := by
        rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
        congr 1
        omega

theorem sq_le_mul_M (n : ℕ) : n * n ≤ (4 * n - 1) * Erdos36.M n := by
  obtain ⟨A, B, hb, hM⟩ := M_attained n
  rw [← hM]
  exact sq_le_mul_maxOverlap hb

theorem quotient_nonneg (n : ℕ) : 0 ≤ Erdos36.MinOverlapQuotient n := by
  unfold Erdos36.MinOverlapQuotient
  positivity

theorem quotient_le_one (n : ℕ) : Erdos36.MinOverlapQuotient n ≤ 1 := by
  unfold Erdos36.MinOverlapQuotient
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast M_le_self n

/-- For every positive `n` the quotient exceeds `1/4`: the upper bound is not vacuous. -/
theorem quarter_lt_quotient {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / 4 < Erdos36.MinOverlapQuotient n := by
  have hR : (n : ℝ) * n ≤ (4 * (n : ℝ) - 1) * (Erdos36.M n : ℝ) := by
    have h := sq_le_mul_M n
    have h' : ((n * n : ℕ) : ℝ) ≤ (((4 * n - 1) * Erdos36.M n : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    simpa using h'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Erdos36.MinOverlapQuotient
  rw [lt_div_iff₀ hn']
  by_contra hcon
  have hcon' : (Erdos36.M n : ℝ) ≤ 1 / 4 * n := not_lt.mp hcon
  have h4 : (0 : ℝ) ≤ 4 * (n : ℝ) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcon' h4
  nlinarith

theorem isBoundedUnder_le : atTop.IsBoundedUnder (· ≤ ·) Erdos36.MinOverlapQuotient :=
  isBoundedUnder_of ⟨1, quotient_le_one⟩

theorem isCoboundedUnder_le : atTop.IsCoboundedUnder (· ≤ ·) Erdos36.MinOverlapQuotient :=
  isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) quotient_nonneg

/-- For this bounded sequence, `limsup ≤ c` has its usual meaning. -/
theorem limsup_le_iff_eventually (c : ℝ) :
    atTop.limsup Erdos36.MinOverlapQuotient ≤ c ↔
      ∀ ε > 0, ∀ᶠ n in atTop, Erdos36.MinOverlapQuotient n < c + ε := by
  rw [limsup_le_iff isCoboundedUnder_le isBoundedUnder_le]
  constructor
  · intro h ε hε
    exact h (c + ε) (by linarith)
  · intro h y hy
    simpa using h (y - c) (by linarith)

/-- A strict bound on the quotient is a statement about one finite splitting. -/
theorem quotient_lt_iff {n : ℕ} (hn : 0 < n) (b : ℝ) :
    Erdos36.MinOverlapQuotient n < b ↔
      ∃ A B : Finset ℤ, Balanced n A B ∧ ∀ k : ℤ, (Erdos36.Overlap A B k : ℝ) < b * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Erdos36.MinOverlapQuotient
  rw [div_lt_iff₀ hn']
  constructor
  · intro h
    obtain ⟨A, B, hb, hM⟩ := M_attained n
    refine ⟨A, B, hb, fun k => lt_of_le_of_lt ?_ h⟩
    exact_mod_cast hM ▸ overlap_le_maxOverlap A B k
  · rintro ⟨A, B, hb, hk⟩
    obtain ⟨k, hk'⟩ := exists_overlap_eq_maxOverlap A B
    refine lt_of_le_of_lt ?_ (hk k)
    exact_mod_cast hk' ▸ M_le_maxOverlap hb

/-- The elementary statement `EventuallyBelow u` (finite sets only, defined with Mathlib alone)
says exactly the same as the upstream `limsup` bound. Nothing from the published proof is used. -/
theorem eventuallyBelow_iff (u : ℝ) :
    EventuallyBelow u ↔ atTop.limsup Erdos36.MinOverlapQuotient ≤ u := by
  rw [limsup_le_iff_eventually]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
    have hn0 : 0 < n := by omega
    obtain ⟨A, B, hd, hu, hA, hB, hk⟩ := hN n (by omega)
    exact (quotient_lt_iff hn0 (u + ε)).mpr
      ⟨A, B, ⟨hd, hu, hA.trans hB.symm⟩, fun k => by rw [overlap_def]; exact hk k⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn0 : 0 < n := by omega
    obtain ⟨A, B, hb, hk⟩ := (quotient_lt_iff hn0 (u + ε)).mp (hN n (by omega))
    exact ⟨A, B, hb.1, hb.2.1, hb.card.1, hb.card.2, fun k => by rw [← overlap_def]; exact hk k⟩

/- ## 3. The published bound, read with the upstream definitions -/

/-- The published fraction. -/
noncomputable abbrev U : ℝ := 336183371864678965 / 882705526964617216

/-- The decimal reading of the fraction. -/
theorem U_decimal : (0.380855632592130237 : ℝ) < U ∧ U < 0.380855632592130238 := by
  constructor <;> norm_num [U]

/-- The public statement of `Overlap.erdos36_upper`, with the upstream `MinOverlapQuotient`. -/
theorem limsup_le_U : atTop.limsup Erdos36.MinOverlapQuotient ≤ U :=
  Overlap.erdos36_upper

/-- The same fact with no `limsup`, `sInf` or `iSup`, and with a statement that mentions no
upstream definition: eventually one partition of `{1, …, 2n}` into two parts of size `n` has
every signed difference count below `(U + ε) n`. -/
theorem upper_elementary : EventuallyBelow (336183371864678965 / 882705526964617216) :=
  (eventuallyBelow_iff U).mpr limsup_le_U

/-- The upstream sequence converges to the project's continuous infimum. -/
theorem tendsto_continuousConstant :
    Tendsto Erdos36.MinOverlapQuotient atTop (𝓝 Overlap.continuousConstant) := by
  have h := Overlap.whiteBridge
  unfold Overlap.WhiteBridge at h
  change Tendsto (fun n : ℕ => (Erdos36.M n : ℝ) / n) atTop _
  simpa only [Overlap.minimumOverlap_eq_erdos36] using h

theorem continuousConstant_le_U : Overlap.continuousConstant ≤ U := by
  have h := Overlap.continuous_upper_bound
  have hU : Overlap.U = U := by norm_num [Overlap.U, U, Overlap.upperNum, Overlap.upperDen]
  rwa [hU] at h

theorem quarter_le_continuousConstant : (1 : ℝ) / 4 ≤ Overlap.continuousConstant :=
  ge_of_tendsto tendsto_continuousConstant
    ((eventually_gt_atTop 0).mono fun _ hn => (quarter_lt_quotient hn).le)

/- ### Statements written exactly as in the upstream file (all are `sorry` there) -/

/-- Upstream `Erdos36.minimum_overlap.variants.upper.erdos_1955`. -/
theorem upstream_upper_erdos_1955 :
    atTop.limsup Erdos36.MinOverlapQuotient ≤ (1 : ℝ) / 2 :=
  limsup_le_U.trans (by norm_num [U])

/-- Upstream `Erdos36.minimum_overlap.variants.upper.MRS_1956`. -/
theorem upstream_upper_MRS_1956 :
    atTop.limsup Erdos36.MinOverlapQuotient ≤ (2 : ℝ) / 5 :=
  limsup_le_U.trans (by norm_num [U])

/-- Upstream `Erdos36.minimum_overlap.variants.upper.haugland_1996`. -/
theorem upstream_upper_haugland_1996 :
    atTop.limsup Erdos36.MinOverlapQuotient ≤ 0.38200298812318988 :=
  limsup_le_U.trans (by norm_num [U])

/-- Upstream `Erdos36.minimum_overlap.variants.upper.haugland_2022`. -/
theorem upstream_upper_haugland_2022 :
    atTop.limsup Erdos36.MinOverlapQuotient ≤ 0.3809268534330870 :=
  limsup_le_U.trans (by norm_num [U])

/-- Upstream `Erdos36.erdos_36.variants.exists`: the limit exists and is below `0.385694`. -/
theorem upstream_exists :
    ∃ c, atTop.Tendsto Erdos36.MinOverlapQuotient (𝓝 c) ∧ c < 0.385694 :=
  ⟨_, tendsto_continuousConstant, continuousConstant_le_U.trans_lt (by norm_num [U])⟩

/-- Upstream `Erdos36.minimum_overlap.variants.lower.erdos_1955`. The proof is the pigeonhole
bound of section 2; it uses nothing from the published proof. -/
theorem upstream_lower_erdos_1955 :
    (1 : ℝ) / 4 ≤ atTop.liminf Erdos36.MinOverlapQuotient :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) quotient_le_one)
    ((eventually_gt_atTop 0).mono fun _ hn => (quarter_lt_quotient hn).le)

/-- The part of upstream's open `Erdos36.erdos_36.variants.upper` that does not mention its
`answer` placeholder. -/
theorem upstream_upper_open_core :
    ∃ c : ℝ, c < 0.380926853433087 ∧ atTop.limsup Erdos36.MinOverlapQuotient ≤ c :=
  ⟨U, by norm_num [U], limsup_le_U⟩

end Erdos36Consumer
