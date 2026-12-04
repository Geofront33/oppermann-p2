import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitBandRow26412

/-! The isolated fee tape agrees with the reference row's checked price function. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredReference

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26412.checked from
  OppermannP2.HalfJointImplicitBandRow26412

set_option Elab.async false
set_option maxRecDepth 30000

attribute [local irreducible] Band.check

private theorem price_eq : CheckedBand.Row26412.price = price := rfl

theorem quotes : Band.check CheckedBand.Row26412.physical Prefix1040.traceThrough1040.state
    1040 CheckedBand.Row26412.picked price 480 6030=true := by
  rw [←price_eq]
  exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26412.checked

#print axioms quotes

end OppermannP2.HalfJoint.ImplicitJoint.CenteredReference
