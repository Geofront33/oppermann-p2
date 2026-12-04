import OppermannP2.Analytic.SchoenfeldJointAnchored
import OppermannP2.Analytic.SchoenfeldGreavesNoPsi
import OppermannP2.HalfJointImplicitMassThrough26108

/-! Join the checked rough-15 rows using the anchored reciprocal-prime estimate. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open SchoenfeldUpstream (JointCompactDeviation JointCompactExit joint_mass_edge
  greaves_mark_prefix_error_without_finite_psi)

/-- The rough-15 joint sieve on its full verified scoring range. -/
theorem implicit_22636_through_26108_of_compact
    (compact : JointCompactDeviation) (anchor : JointCompactExit) {n : ℕ}
    (score : InFiniteScore 22636 26108 n) : HoldsAt n :=
  implicit_mass_22636_through_26108 (joint_mass_edge compact anchor)
    greaves_mark_prefix_error_without_finite_psi score

#print axioms implicit_22636_through_26108_of_compact

end OppermannP2.HalfJoint.ImplicitJoint
