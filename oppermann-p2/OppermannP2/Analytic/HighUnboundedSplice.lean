import OppermannP2.Analytic.HighPilotAndEarlyTailVerified
import OppermannP2.Analytic.ReciprocalCompactSplice
import OppermannP2.Analytic.TailA10NoPsiFinite

/-! Join the nearby dyadic witnesses to both branches of the integrated tail. -/

namespace OppermannP2

open SchoenfeldUpstream

set_option exponentiation.threshold 24000

theorem high_3589_of_compact_reciprocals (slabs : TailA8Repriced.NoFinitePsi.AllSlabs)
    (compact : CompactReciprocalBound) (exit : CompactReciprocalExit)
    {n : ℕ} (lower : Nat.sqrt (2^3589) ≤ n) : HoldsAt n := by
  by_cases a8 : 4952*10^537 ≤ n
  · exact TailA8Repriced.NoFinitePsi.full_tail_of_ratio slabs
      (bjsProductRatio_of_compact_reciprocals compact exit) a8
  exact high_3589_through_10_pow_978 lower ((lt_of_not_ge a8).le.trans (by decide +kernel))

#print axioms high_3589_of_compact_reciprocals

end OppermannP2
