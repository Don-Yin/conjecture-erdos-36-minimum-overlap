-- Modified here from Hallllllll's numerical verification for the new data.
import Overlap.Data

/-! Only heights are supplied. The kernel recovers the signed-lag coefficients from their
packed product, checks the repacking identity and verifies the maximum and its index. -/
namespace Overlap
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 150000

theorem height_count : heights.size = N := by decide +kernel
theorem height_box : heights.high ≤ D := by decide +kernel
theorem height_mass : 2 * heights.total = N * D := by decide +kernel
theorem event_count : events.size = 2*N-1 := by decide +kernel
theorem event_peak : events.high = peak := by decide +kernel
theorem packed_certificate : heights.pack B * heights.other B D = events.pack B := by decide +kernel

/-- Check the zero-based peak index separately from the maximum over all leaves.
`drop` followed by `head?` returns `none` if the index is out of range. -/
theorem event_peak_entry : (events.items.drop peakIndex).head? = some peak := by decide +kernel

#print axioms packed_certificate
#print axioms event_peak_entry
end Overlap
