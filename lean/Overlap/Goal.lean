import Overlap.Spec

namespace Overlap
open Filter
noncomputable section

/-- The previous record, as a rational number, not a rounded-up decimal. -/
def previous : ℚ := 477745309083403621075297261602751 / 1254400000000000000000000000000000

/-- Target: a strictly improved rational witness for both standard formulations. -/
def BeatsPR429 : Prop := ∃ u : ℚ, u < previous ∧ continuousConstant ≤ (u : ℝ) ∧
  limsup (fun n : ℕ => (minimumOverlap n : ℝ) / n) atTop ≤ (u : ℝ)

end
end Overlap
