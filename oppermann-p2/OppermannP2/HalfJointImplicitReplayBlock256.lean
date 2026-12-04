import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock256

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-256.bin", 256, 32

noncomputable def values : ℕ → State
  | 0 => state256
  | 1 => state257
  | 2 => state258
  | 3 => state259
  | 4 => state260
  | 5 => state261
  | 6 => state262
  | 7 => state263
  | 8 => state264
  | 9 => state265
  | 10 => state266
  | 11 => state267
  | 12 => state268
  | 13 => state269
  | 14 => state270
  | 15 => state271
  | 16 => state272
  | 17 => state273
  | 18 => state274
  | 19 => state275
  | 20 => state276
  | 21 => state277
  | 22 => state278
  | 23 => state279
  | 24 => state280
  | 25 => state281
  | 26 => state282
  | 27 => state283
  | 28 => state284
  | 29 => state285
  | 30 => state286
  | 31 => state287
  | _ => state288

noncomputable def trace : StageTrace 256 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step256
    · exact step257
    · exact step258
    · exact step259
    · exact step260
    · exact step261
    · exact step262
    · exact step263
    · exact step264
    · exact step265
    · exact step266
    · exact step267
    · exact step268
    · exact step269
    · exact step270
    · exact step271
    · exact step272
    · exact step273
    · exact step274
    · exact step275
    · exact step276
    · exact step277
    · exact step278
    · exact step279
    · exact step280
    · exact step281
    · exact step282
    · exact step283
    · exact step284
    · exact step285
    · exact step286
    · exact step287

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock256
