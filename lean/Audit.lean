import Overlap.Goal
import Overlap.FormalConjecturesBridge

namespace Overlap
open Filter
noncomputable section

abbrev newUpper : ℚ := (upperNum : ℚ) / upperDen

/-- The 37,632-cell bound proved in the frozen v1.0.0 release. -/
abbrev releasedUpper : ℚ := 3583089818125511008045351815300523 / 9408000000000000000000000000000000

theorem improves_v1 : newUpper < releasedUpper := by
  norm_num [newUpper, releasedUpper, upperNum, upperDen]

theorem improved : newUpper < previous := improves_v1.trans (by norm_num [releasedUpper, previous])

theorem beats_pr429 : BeatsPR429 := by
  refine ⟨newUpper,improved,?_,?_⟩
  · simpa only [newUpper,Rat.cast_div,Rat.cast_natCast] using continuous_upper_bound
  · simpa only [newUpper,Rat.cast_div,Rat.cast_natCast] using discrete_upper_bound

/-- Public numerical theorem in the original problem's one-based integer-site convention. -/
theorem erdos36_upper : atTop.limsup Erdos36.MinOverlapQuotient ≤
    336183371864678965 / 882705526964617216 :=
  erdos36_discrete_upper_bound

#check erdos36_upper

#print axioms packed_certificate
#print axioms event_peak_entry
#print axioms witness_peak_shift
#print axioms witness_supremum_exact
#print axioms continuous_upper_bound
#print axioms improves_v1
#print axioms improved
#print axioms beats_pr429
#print axioms erdos36_upper
end
end Overlap
