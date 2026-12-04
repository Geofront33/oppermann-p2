import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock288

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-288.bin", 288, 32

noncomputable def values : ℕ → State
  | 0 => state288
  | 1 => state289
  | 2 => state290
  | 3 => state291
  | 4 => state292
  | 5 => state293
  | 6 => state294
  | 7 => state295
  | 8 => state296
  | 9 => state297
  | 10 => state298
  | 11 => state299
  | 12 => state300
  | 13 => state301
  | 14 => state302
  | 15 => state303
  | 16 => state304
  | 17 => state305
  | 18 => state306
  | 19 => state307
  | 20 => state308
  | 21 => state309
  | 22 => state310
  | 23 => state311
  | 24 => state312
  | 25 => state313
  | 26 => state314
  | 27 => state315
  | 28 => state316
  | 29 => state317
  | 30 => state318
  | 31 => state319
  | _ => state320

noncomputable def trace : StageTrace 288 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step288
    · exact step289
    · exact step290
    · exact step291
    · exact step292
    · exact step293
    · exact step294
    · exact step295
    · exact step296
    · exact step297
    · exact step298
    · exact step299
    · exact step300
    · exact step301
    · exact step302
    · exact step303
    · exact step304
    · exact step305
    · exact step306
    · exact step307
    · exact step308
    · exact step309
    · exact step310
    · exact step311
    · exact step312
    · exact step313
    · exact step314
    · exact step315
    · exact step316
    · exact step317
    · exact step318
    · exact step319

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock288
