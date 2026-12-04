import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock16

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-16.bin", 16, 16

noncomputable def values : ℕ → State
  | 0 => state16
  | 1 => state17
  | 2 => state18
  | 3 => state19
  | 4 => state20
  | 5 => state21
  | 6 => state22
  | 7 => state23
  | 8 => state24
  | 9 => state25
  | 10 => state26
  | 11 => state27
  | 12 => state28
  | 13 => state29
  | 14 => state30
  | 15 => state31
  | _ => state32

noncomputable def trace : StageTrace 16 16 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step16
    · exact step17
    · exact step18
    · exact step19
    · exact step20
    · exact step21
    · exact step22
    · exact step23
    · exact step24
    · exact step25
    · exact step26
    · exact step27
    · exact step28
    · exact step29
    · exact step30
    · exact step31

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock16
