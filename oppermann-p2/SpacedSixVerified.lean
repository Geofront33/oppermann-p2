import SpacedFiniteTransition
import SpacedSixQuoteJoin
import SpacedSixRows

namespace OppermannP2

open HalfTerminalFive

set_option exponentiation.threshold 45000

/-- Both open half-intervals admit the same count bound throughout the
finite transition. The powers express the cutoffs on `log₂ (n² + 2*n)`. -/
theorem spacedSix_count {n : ℕ} (lower : 2^78 ≤ n^2+2*n) (upper : n^2+2*n < 2^489) :
    TentCountAt 3421467 n :=
  SpacedSixBudgets.counts_at_height
    PromotedCutoff.SpacedReplayThrough2400.states
    (PromotedCutoff.SpacedSixRows.coverage PromotedCutoff.SpacedReplayThrough2400.seed_frame
      SpacedSixQuoteJoin.sound)
    lower upper

theorem spacedSix_holdsAt {n : ℕ} (lower : 2^78 ≤ n^2+2*n) (upper : n^2+2*n < 2^489) :
    HoldsAt n := by
  apply SpacedSixBudgets.holds_of_count _ (spacedSix_count lower upper)
  by_contra! small
  interval_cases n <;> norm_num at lower

#print axioms spacedSix_count
#print axioms spacedSix_holdsAt

end OppermannP2
