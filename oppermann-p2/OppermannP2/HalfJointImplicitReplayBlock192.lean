import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock192

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-192.bin", 192, 32

noncomputable def values : ℕ → State
  | 0 => state192
  | 1 => state193
  | 2 => state194
  | 3 => state195
  | 4 => state196
  | 5 => state197
  | 6 => state198
  | 7 => state199
  | 8 => state200
  | 9 => state201
  | 10 => state202
  | 11 => state203
  | 12 => state204
  | 13 => state205
  | 14 => state206
  | 15 => state207
  | 16 => state208
  | 17 => state209
  | 18 => state210
  | 19 => state211
  | 20 => state212
  | 21 => state213
  | 22 => state214
  | 23 => state215
  | 24 => state216
  | 25 => state217
  | 26 => state218
  | 27 => state219
  | 28 => state220
  | 29 => state221
  | 30 => state222
  | 31 => state223
  | _ => state224

noncomputable def trace : StageTrace 192 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step192
    · exact step193
    · exact step194
    · exact step195
    · exact step196
    · exact step197
    · exact step198
    · exact step199
    · exact step200
    · exact step201
    · exact step202
    · exact step203
    · exact step204
    · exact step205
    · exact step206
    · exact step207
    · exact step208
    · exact step209
    · exact step210
    · exact step211
    · exact step212
    · exact step213
    · exact step214
    · exact step215
    · exact step216
    · exact step217
    · exact step218
    · exact step219
    · exact step220
    · exact step221
    · exact step222
    · exact step223

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock192
