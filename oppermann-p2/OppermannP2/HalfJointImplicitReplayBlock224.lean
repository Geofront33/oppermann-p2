import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock224

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-224.bin", 224, 32

noncomputable def values : ℕ → State
  | 0 => state224
  | 1 => state225
  | 2 => state226
  | 3 => state227
  | 4 => state228
  | 5 => state229
  | 6 => state230
  | 7 => state231
  | 8 => state232
  | 9 => state233
  | 10 => state234
  | 11 => state235
  | 12 => state236
  | 13 => state237
  | 14 => state238
  | 15 => state239
  | 16 => state240
  | 17 => state241
  | 18 => state242
  | 19 => state243
  | 20 => state244
  | 21 => state245
  | 22 => state246
  | 23 => state247
  | 24 => state248
  | 25 => state249
  | 26 => state250
  | 27 => state251
  | 28 => state252
  | 29 => state253
  | 30 => state254
  | 31 => state255
  | _ => state256

noncomputable def trace : StageTrace 224 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step224
    · exact step225
    · exact step226
    · exact step227
    · exact step228
    · exact step229
    · exact step230
    · exact step231
    · exact step232
    · exact step233
    · exact step234
    · exact step235
    · exact step236
    · exact step237
    · exact step238
    · exact step239
    · exact step240
    · exact step241
    · exact step242
    · exact step243
    · exact step244
    · exact step245
    · exact step246
    · exact step247
    · exact step248
    · exact step249
    · exact step250
    · exact step251
    · exact step252
    · exact step253
    · exact step254
    · exact step255

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock224
