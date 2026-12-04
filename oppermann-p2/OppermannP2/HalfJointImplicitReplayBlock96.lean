import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock96

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-96.bin", 96, 32

noncomputable def values : ℕ → State
  | 0 => state96
  | 1 => state97
  | 2 => state98
  | 3 => state99
  | 4 => state100
  | 5 => state101
  | 6 => state102
  | 7 => state103
  | 8 => state104
  | 9 => state105
  | 10 => state106
  | 11 => state107
  | 12 => state108
  | 13 => state109
  | 14 => state110
  | 15 => state111
  | 16 => state112
  | 17 => state113
  | 18 => state114
  | 19 => state115
  | 20 => state116
  | 21 => state117
  | 22 => state118
  | 23 => state119
  | 24 => state120
  | 25 => state121
  | 26 => state122
  | 27 => state123
  | 28 => state124
  | 29 => state125
  | 30 => state126
  | 31 => state127
  | _ => state128

noncomputable def trace : StageTrace 96 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step96
    · exact step97
    · exact step98
    · exact step99
    · exact step100
    · exact step101
    · exact step102
    · exact step103
    · exact step104
    · exact step105
    · exact step106
    · exact step107
    · exact step108
    · exact step109
    · exact step110
    · exact step111
    · exact step112
    · exact step113
    · exact step114
    · exact step115
    · exact step116
    · exact step117
    · exact step118
    · exact step119
    · exact step120
    · exact step121
    · exact step122
    · exact step123
    · exact step124
    · exact step125
    · exact step126
    · exact step127

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock96
