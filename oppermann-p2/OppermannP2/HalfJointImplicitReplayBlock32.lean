import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock32

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-32.bin", 32, 32

noncomputable def values : ℕ → State
  | 0 => state32
  | 1 => state33
  | 2 => state34
  | 3 => state35
  | 4 => state36
  | 5 => state37
  | 6 => state38
  | 7 => state39
  | 8 => state40
  | 9 => state41
  | 10 => state42
  | 11 => state43
  | 12 => state44
  | 13 => state45
  | 14 => state46
  | 15 => state47
  | 16 => state48
  | 17 => state49
  | 18 => state50
  | 19 => state51
  | 20 => state52
  | 21 => state53
  | 22 => state54
  | 23 => state55
  | 24 => state56
  | 25 => state57
  | 26 => state58
  | 27 => state59
  | 28 => state60
  | 29 => state61
  | 30 => state62
  | 31 => state63
  | _ => state64

noncomputable def trace : StageTrace 32 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step32
    · exact step33
    · exact step34
    · exact step35
    · exact step36
    · exact step37
    · exact step38
    · exact step39
    · exact step40
    · exact step41
    · exact step42
    · exact step43
    · exact step44
    · exact step45
    · exact step46
    · exact step47
    · exact step48
    · exact step49
    · exact step50
    · exact step51
    · exact step52
    · exact step53
    · exact step54
    · exact step55
    · exact step56
    · exact step57
    · exact step58
    · exact step59
    · exact step60
    · exact step61
    · exact step62
    · exact step63

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock32
