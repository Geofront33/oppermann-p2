import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitStages00

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock0

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

open Stages00

noncomputable def values : ℕ → State
  | 0 => state0
  | 1 => state1
  | 2 => state2
  | 3 => state3
  | 4 => state4
  | 5 => state5
  | 6 => state6
  | 7 => state7
  | 8 => state8
  | 9 => state9
  | 10 => state10
  | 11 => state11
  | 12 => state12
  | 13 => state13
  | 14 => state14
  | 15 => state15
  | _ => state16

noncomputable def trace : StageTrace 0 16 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step0
    · exact step1
    · exact step2
    · exact step3
    · exact step4
    · exact step5
    · exact step6
    · exact step7
    · exact step8
    · exact step9
    · exact step10
    · exact step11
    · exact step12
    · exact step13
    · exact step14
    · exact step15

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock0
