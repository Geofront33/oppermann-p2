import OppermannP2.Analytic.AdaptiveFiniteMoments

/-! Join disjoint, individually certified prime-bitmap slices. -/
namespace OppermannP2.AdaptiveStrongMoments

open Finset AdaptiveFiniteMoments LegendreP2.CompletePrimes

theorem slice_split {lo mid hi : ℕ} (lm : lo ≤ mid) (mh : mid ≤ hi) (cap : hi ≤ limit) :
    sliceMoment lo hi true = sliceMoment lo mid true + sliceMoment mid hi true := by
  rw [sliceMoment_eq cap, sliceMoment_eq (mh.trans cap),sliceMoment_eq cap]
  simp only [sum_filter]
  exact (sum_Ico_consecutive _ lm mh).symm

end OppermannP2.AdaptiveStrongMoments
