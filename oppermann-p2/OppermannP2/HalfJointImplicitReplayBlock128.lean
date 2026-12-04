import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock128

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-128.bin", 128, 32

noncomputable def values : ℕ → State
  | 0 => state128
  | 1 => state129
  | 2 => state130
  | 3 => state131
  | 4 => state132
  | 5 => state133
  | 6 => state134
  | 7 => state135
  | 8 => state136
  | 9 => state137
  | 10 => state138
  | 11 => state139
  | 12 => state140
  | 13 => state141
  | 14 => state142
  | 15 => state143
  | 16 => state144
  | 17 => state145
  | 18 => state146
  | 19 => state147
  | 20 => state148
  | 21 => state149
  | 22 => state150
  | 23 => state151
  | 24 => state152
  | 25 => state153
  | 26 => state154
  | 27 => state155
  | 28 => state156
  | 29 => state157
  | 30 => state158
  | 31 => state159
  | _ => state160

noncomputable def trace : StageTrace 128 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step128
    · exact step129
    · exact step130
    · exact step131
    · exact step132
    · exact step133
    · exact step134
    · exact step135
    · exact step136
    · exact step137
    · exact step138
    · exact step139
    · exact step140
    · exact step141
    · exact step142
    · exact step143
    · exact step144
    · exact step145
    · exact step146
    · exact step147
    · exact step148
    · exact step149
    · exact step150
    · exact step151
    · exact step152
    · exact step153
    · exact step154
    · exact step155
    · exact step156
    · exact step157
    · exact step158
    · exact step159

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock128
