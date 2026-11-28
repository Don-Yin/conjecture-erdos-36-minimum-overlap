-- Modified here from Hallllllll's Overlap/DiscreteUpper.lean for this witness.
import Overlap.DiscreteLimit
import Overlap.Main

namespace Overlap
open Filter

/-- The 37,632-cell certificate gives an unconditional bound on the discrete limsup. -/
theorem discrete_upper_bound :
    limsup (fun n : ℕ => (minimumOverlap n : ℝ)/n) atTop ≤ U :=
  discrete_limsup_le_continuous.trans continuous_upper_bound

#print axioms discrete_upper_bound
end Overlap
