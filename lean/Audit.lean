import Overlap.Goal
import Overlap.FormalConjecturesBridge

namespace Overlap
open Filter
noncomputable section

abbrev newUpper : ℚ := (upperNum : ℚ) / upperDen

/-- The exact certified endpoint of the earlier two-cell transfers. -/
abbrev pairRoundUpper : ℚ := 1791544909062760729641528710562983 / 4704000000000000000000000000000000

theorem improved_pair_round : newUpper < pairRoundUpper := by
  norm_num [newUpper, pairRoundUpper, upperNum, upperDen]

theorem improved : newUpper < previous := improved_pair_round.trans (by norm_num [pairRoundUpper, previous])

theorem beats_pr429 : BeatsPR429 := by
  refine ⟨newUpper,improved,?_,?_⟩
  · simpa only [newUpper,Rat.cast_div,Rat.cast_natCast] using continuous_upper_bound
  · simpa only [newUpper,Rat.cast_div,Rat.cast_natCast] using discrete_upper_bound

/-- Public numerical theorem in the original problem's one-based integer-site convention. -/
theorem erdos36_upper : atTop.limsup Erdos36.MinOverlapQuotient ≤
    3583089818125511008045351815300523 / 9408000000000000000000000000000000 :=
  erdos36_discrete_upper_bound

#print axioms packed_certificate
#print axioms event_peak_entry
#print axioms witness_peak_shift
#print axioms witness_supremum_exact
#print axioms continuous_upper_bound
#print axioms improved_pair_round
#print axioms improved
#print axioms beats_pr429
#print axioms erdos36_upper
end
end Overlap
