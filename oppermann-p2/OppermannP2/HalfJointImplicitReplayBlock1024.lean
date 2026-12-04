import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock1024

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-1024.bin", 1024, 16

noncomputable def values : ℕ → State
  | 0 => state1024
  | 1 => state1025
  | 2 => state1026
  | 3 => state1027
  | 4 => state1028
  | 5 => state1029
  | 6 => state1030
  | 7 => state1031
  | 8 => state1032
  | 9 => state1033
  | 10 => state1034
  | 11 => state1035
  | 12 => state1036
  | 13 => state1037
  | 14 => state1038
  | 15 => state1039
  | _ => state1040

noncomputable def trace : StageTrace 1024 16 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step1024
    · exact step1025
    · exact step1026
    · exact step1027
    · exact step1028
    · exact step1029
    · exact step1030
    · exact step1031
    · exact step1032
    · exact step1033
    · exact step1034
    · exact step1035
    · exact step1036
    · exact step1037
    · exact step1038
    · exact step1039

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock1024
