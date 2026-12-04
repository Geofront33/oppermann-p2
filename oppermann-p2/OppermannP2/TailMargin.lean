import Mathlib

namespace OppermannP2

/-- The three cases in the Legendre manuscript's large-height appendix. -/
inductive TailBand
  | first | second | large

noncomputable def modelFloor : TailBand → ℝ
  | .first => 121 / 20000
  | .second => 17 / 50000
  | .large => 3646 / 25000000

noncomputable def discrepancyCap : TailBand → ℝ
  | .first => 299 / 50000
  | .second => 1 / 100000
  | .large => 2211 / 20000000

/-- Positivity after the half-interval cost and the repeated-factor deduction. -/
theorem tail_margin (band : TailBand) (model discrepancy repeated : ℝ)
    (modelBound : modelFloor band ≤ model)
    (discrepancyBound : discrepancy ≤ (100 / 99) * discrepancyCap band)
    (repeatedBound : repeated ≤ 1 / 1000000) :
    0 < model - discrepancy - repeated := by
  cases band <;> norm_num [modelFloor, discrepancyCap] at * <;> linarith

/-- For `n ≥ 199`, the shorter half contains at least `99/100 · (n+1)` integers. -/
theorem half_length (n : ℕ) (large : 199 ≤ n) :
    99 * (n + 1) ≤ 100 * (n - 1) := by
  omega

end OppermannP2
