import Mathlib.Topology.Order.LiminfLimsup
import Overlap.Numerical
import Overlap.Profile
import Overlap.CellApprox

/-! Adaptation of Hallllllll's certificate-to-bound proof for the generated witness.
The maximum of the reconstructed digits bounds every grid vertex; one entry gives the attaining shift. -/
namespace Overlap
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
attribute [local irreducible] heights events

def nums := heights.items
def width : ℝ := 2 / (N:ℝ)
def h : ℝ → ℝ := step width (values nums D)
def g : ℝ → ℝ := step width (remaining nums D)
abbrev U : ℝ := (upperNum : ℝ) / (upperDen : ℝ)

theorem num_count : nums.length = N := (Tree.length_items _).trans height_count
theorem num_box (i : Fin nums.length) : nums[i.val] ≤ D :=
  (Tree.le_high (t := heights) (List.getElem_mem _)).trans height_box
theorem num_mass : 2*nums.sum = N*D := by
  rw [nums,Tree.sum_items]; exact height_mass

private theorem width_pos : 0 < width := by norm_num [width,N]
private theorem extent : (nums.length:ℝ)*width = 2 := by rw [num_count]; norm_num [width,N]

theorem complement_h : g = complement h := by
  rw [g, h, complement_step_of_extent width_pos extent]
  apply congrArg (step width)
  funext i
  simp only [remaining, values, Nat.cast_sub (num_box i)]
  norm_num [D]; ring

theorem admissible_h : Admissible h := by
  apply admissible_step_of_mass width_pos extent
  · intro i
    unfold values
    refine ⟨by positivity, (div_le_one (by norm_num [D])).mpr ?_⟩
    exact_mod_cast num_box i
  · rw [values_sum]
    have m : (2:ℝ)*nums.sum = N*D := by exact_mod_cast num_mass
    norm_num [width,N,D] at m ⊢
    linarith

private theorem certified_digits : exactDigits nums D = events.items := by
  exact digits_certified (b := B) (p := peak) (by norm_num [B]) height_box
    (by rw [height_count]; norm_num [N,D,B]) event_peak.le (by norm_num [peak,B])
    (by rw [height_count]; exact event_count) packed_certificate

private theorem scaled_peak : (peak : ℝ) * (width / (D : ℝ)^2) = U := by
  norm_num [N, D, peak, width, U, upperNum, upperDen]

theorem witness_vertex_bound (k : ℤ) : vertex width (values nums D) (remaining nums D) k ≤ U := by
  by_cases hin : -(nums.length : ℤ) < k ∧ k < (nums.length : ℤ)
  · have hk : (k+(nums.length:ℤ)-1).toNat < 2*nums.length-1 := by omega
    have mem : event nums D (k+(nums.length:ℤ)-1).toNat ∈ exactDigits nums D :=
      List.mem_ofFn.mpr ⟨⟨_,hk⟩,rfl⟩
    rw [certified_digits] at mem
    rw [vertex_event _ _ _ _ hin.1 hin.2, ← scaled_peak]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg width_pos.le (sq_nonneg _))
    exact_mod_cast (Tree.le_high mem).trans event_peak.le
  · rw [vertex_outside _ _ _ _ (by omega)]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem witness_all_shifts (s : ℝ) : overlap h (complement h) s ≤ U := by
  rw [← complement_h]
  exact continuous_le width width_pos _ _ _ witness_vertex_bound s

/-- With `g (x - s)`, the certified peak is reached by translating the complement
4,476 cells to the left: coefficient index `14339` is lag `14339 - (18816 - 1)`. -/
theorem witness_peak_shift : overlap h (complement h) ((peakLag : ℝ) * width) = U := by
  have hlo : -(nums.length : ℤ) < peakLag := by rw [num_count]; decide
  have hhi : peakLag < (nums.length : ℤ) := by rw [num_count]; decide
  have idx : (peakLag + (nums.length : ℤ) - 1).toNat = peakIndex := by rw [num_count]; decide
  have hi : peakIndex < 2 * nums.length - 1 := by rw [num_count]; decide
  have hev : event nums D peakIndex = peak := by
    simpa only [List.head?_drop, ← certified_digits, exactDigits, List.getElem?_ofFn,
      dif_pos hi, Option.some.injEq] using event_peak_entry
  rw [← complement_h, h, g, grid_value _ width_pos.le, vertex_event _ _ _ _ hlo hhi,
    idx, hev, scaled_peak]

theorem witness_supremum_exact : sSup (range (overlap h (complement h))) = U :=
  (show IsGreatest (range (overlap h (complement h))) U from
    ⟨⟨_, witness_peak_shift⟩, forall_mem_range.mpr witness_all_shifts⟩).csSup_eq

theorem continuous_upper_bound : continuousConstant ≤ U := by
  -- The upper bound only needs the inequality at each shift, not the peak location.
  refine le_trans (b := sSup (range (overlap h (complement h)))) ?_
    (csSup_le (range_nonempty _) (forall_mem_range.mpr witness_all_shifts))
  refine csInf_le ?_ (show ∃ f, Admissible f ∧ _ from ⟨h, admissible_h, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨s, rfl⟩
  exact integral_nonneg (fun x => mul_nonneg (hf.2.1 x).1 (complement_box hf.2.1 _).1)

#print axioms witness_supremum_exact
#print axioms continuous_upper_bound
end
end Overlap
