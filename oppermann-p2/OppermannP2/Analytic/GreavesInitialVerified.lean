import OppermannP2.Analytic.GreavesSharedNoPsi
import OppermannP2.Analytic.SchoenfeldGreavesMixedVerified
import OppermannP2.HalfGreavesRow37

/-! Join the checked initial range and the exact and mixed Greaves rows. -/

namespace OppermannP2.HalfGreaves

open LegendreP2
open DescriptorCache (descriptors4096 descriptors4096_verified)
open SubpacketBound (row_of_columns_with_prefix)
open SubpacketBound.Row37Pilot (profile)
open SubpacketBound.ExactRow37 (bounds positive rowIndex through316)
open SchoenfeldUpstream (greaves_mark_prefix_error_without_finite_psi)
open private row_checks from OppermannP2.HalfGreavesRow37Totals

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem row37_with_prefix (prefixError : MarkPrefixBound) {n : ℕ}
    (lower : 2^91-1 ≤ n) (upper : n ≤ 2^92-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=91) (upper:=92)
    (by omega : 2^91 ≤ n+1) (by omega : n+1 ≤ 2^92)
  exact @row_of_columns_with_prefix prefixError 1 profile descriptors4096 descriptors4096_verified
    .eight bounds rowIndex (row_checks through316) positive n score

theorem initial_through102 {n : ℕ} (lower : 2 ≤ n) (upper : n ≤ 2^102-1) : HoldsAt n := by
  by_cases earlier : n ≤ 2^91-1
  · exact initial_through91 lower earlier
  by_cases atRow37 : n ≤ 2^92-1
  · exact row37_with_prefix greaves_mark_prefix_error_without_finite_psi (by omega) atRow37
  · have score := finite_score_in_power_range (lower:=92) (upper:=102)
      (by omega : 2^92 ≤ n+1) (by omega : n+1 ≤ 2^102)
    exact MixedFamily.rows_38_to_51 score

#print axioms row37_with_prefix
#print axioms initial_through102

end OppermannP2.HalfGreaves
