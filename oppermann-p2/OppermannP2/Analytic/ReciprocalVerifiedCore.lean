import OppermannP2.Analytic.ReciprocalCertificate.T131072G4.Tail12Stage0233
import OppermannP2.Analytic.ReciprocalCompactSplice
import OppermannP2.HalfJointImplicitGroups

/-! The finite sieve's witnessed reciprocal cut and joint mass bound. -/

namespace OppermannP2

open SchoenfeldUpstream
open ButheTransfer.ReciprocalBins

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 24000

theorem verified_compact_reciprocal_splices :
    CompactReciprocalBound ∧ CompactReciprocalExit ∧ JointCompactDeviation ∧ JointCompactExit :=
  compact_splices_of_carry reciprocal0233_9_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verified_joint_mass_edge : HalfJoint.ImplicitGroups.MassEdgeBound := by
  intro u hu
  exact joint_mass_edge verified_compact_reciprocal_splices.2.2.1
    verified_compact_reciprocal_splices.2.2.2 hu

#print axioms verified_compact_reciprocal_splices
#print axioms verified_joint_mass_edge

end OppermannP2
