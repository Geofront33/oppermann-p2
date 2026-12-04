import OppermannP2.Analytic.GreavesInitialVerified
import OppermannP2.Analytic.SchoenfeldGreavesAnchorBlocks
import OppermannP2.Analytic.SchoenfeldGreavesNoPsi
import OppermannP2.Analytic.SchoenfeldThetaAnchor30
import OppermannP2.HalfJointRefinedErrorsThrough22636

/-! The initial refined joint band with all its analytic inputs discharged. -/

namespace OppermannP2.HalfJoint

set_option exponentiation.threshold 24000
set_option maxRecDepth 25000

theorem refined_13000_through_22636 {n : ℕ}
    (band : InFiniteScore 13000 22636 n) : HoldsAt n :=
  refined_errors_through_22636
    (fun _ lo hi => SchoenfeldUpstream.refined_group_errors_of_anchor30
      SchoenfeldUpstream.theta_anchor30 lo hi)
    SchoenfeldUpstream.greaves_mark_prefix_error_without_finite_psi band

theorem initial_through22636 {n : ℕ} (start : 2 ≤ n)
    (endScore : (n+1)^128 ≤ 2^22636) : HoldsAt n := by
  by_cases early : n ≤ 2^102-1
  · exact HalfGreaves.initial_through102 start early
  have lower : 2^102 ≤ n+1 := by omega
  have same : (2^102:ℕ)^128=2^13056 := by
    rw [← pow_mul]
  have ordered : (2:ℕ)^13000 ≤ 2^13056 := Nat.pow_le_pow_right (by decide) (by decide)
  have bandStart : (2:ℕ)^13056 ≤ (n+1)^128 := by
    rw [← same]
    exact Nat.pow_le_pow_left lower 128
  exact refined_13000_through_22636 ⟨ordered.trans bandStart,endScore⟩

#print axioms refined_13000_through_22636
#print axioms initial_through22636

end OppermannP2.HalfJoint
