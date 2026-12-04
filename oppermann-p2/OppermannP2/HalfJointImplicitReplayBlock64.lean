import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock64

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-64.bin", 64, 32

noncomputable def values : ℕ → State
  | 0 => state64
  | 1 => state65
  | 2 => state66
  | 3 => state67
  | 4 => state68
  | 5 => state69
  | 6 => state70
  | 7 => state71
  | 8 => state72
  | 9 => state73
  | 10 => state74
  | 11 => state75
  | 12 => state76
  | 13 => state77
  | 14 => state78
  | 15 => state79
  | 16 => state80
  | 17 => state81
  | 18 => state82
  | 19 => state83
  | 20 => state84
  | 21 => state85
  | 22 => state86
  | 23 => state87
  | 24 => state88
  | 25 => state89
  | 26 => state90
  | 27 => state91
  | 28 => state92
  | 29 => state93
  | 30 => state94
  | 31 => state95
  | _ => state96

noncomputable def trace : StageTrace 64 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step64
    · exact step65
    · exact step66
    · exact step67
    · exact step68
    · exact step69
    · exact step70
    · exact step71
    · exact step72
    · exact step73
    · exact step74
    · exact step75
    · exact step76
    · exact step77
    · exact step78
    · exact step79
    · exact step80
    · exact step81
    · exact step82
    · exact step83
    · exact step84
    · exact step85
    · exact step86
    · exact step87
    · exact step88
    · exact step89
    · exact step90
    · exact step91
    · exact step92
    · exact step93
    · exact step94
    · exact step95

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock64
