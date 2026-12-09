import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A crossed sieve level narrows the short support in the checked branch.
In the unchecked branch the first suffix test supplies a smoothness bound. -/

namespace OppermannP2.PivotSmoothSupport

theorem routed_head_bounds {total boundary head pivot middle suffix slack : ℝ}
    (budget : slack+head+pivot+middle+suffix=total)
    (cross : boundary < middle+pivot) (middleEnvelope : pivot ≤ suffix+slack) :
    head+suffix < total-boundary-slack ∧ head+pivot < total-boundary := by
  constructor <;> linarith only [budget,cross,middleEnvelope]

theorem checked_short_support {total boundary head pivot middle suffix slack : ℝ}
    (budget : slack+head+pivot+middle+suffix=total) (slackNonnegative : 0 ≤ slack)
    (cross : boundary < middle+pivot) (ordered : pivot ≤ head)
    (checkedTest : middle+head+3*pivot ≤ total) :
    head+pivot+suffix < (4/3)*(total-boundary) := by
  have pivotBound : 3*pivot < total-boundary := by linarith only [cross,ordered,checkedTest]
  linarith only [budget,cross,slackNonnegative,pivotBound]

/-- The row is at least its dyadic base. Its head and pivot logs fit the
crossing bound, so the residual word has size at least `exp (halfGap-loss)`.
The first suffix factor is tested, and all later factors are no larger. -/
theorem unchecked_suffix_support {halfGap loss head pivot headLog pivotLog suffixLog firstSuffix : ℝ}
    (headBound : headLog ≤ head) (pivotBound : pivotLog ≤ pivot)
    (pairBound : head+pivot < 2*halfGap) (row : 3*halfGap-loss ≤ headLog+pivotLog+suffixLog)
    (headFloor : halfGap-loss ≤ head) (nextTest : 3*firstSuffix ≤ 2*halfGap-head) :
    halfGap-loss < suffixLog ∧ firstSuffix ≤ (halfGap+loss)/3 := by
  constructor
  · linarith only [headBound,pivotBound,pairBound,row]
  · linarith only [headFloor,nextTest]

theorem normalized_smooth_parameter {halfGap loss suffixLog bound : ℝ}
    (positive : 0 < bound) (total : 0 < halfGap+loss) (lossFits : loss ≤ halfGap)
    (suffixSize : halfGap-loss ≤ suffixLog) (smoothBound : bound ≤ (halfGap+loss)/3) :
    3*(halfGap-loss)/(halfGap+loss) ≤ suffixLog/bound := by
  have shorter : 0 ≤ halfGap-loss := sub_nonneg.mpr lossFits
  have factor : 0 ≤ 3*(halfGap-loss) := mul_nonneg (by norm_num) shorter
  apply (le_div_iff₀ positive).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ total).mpr
  have smooth := mul_le_mul_of_nonneg_left smoothBound factor
  have counted := mul_le_mul_of_nonneg_right suffixSize total.le
  nlinarith only [smooth,counted]

#print axioms routed_head_bounds
#print axioms checked_short_support
#print axioms unchecked_suffix_support
#print axioms normalized_smooth_parameter

end OppermannP2.PivotSmoothSupport
