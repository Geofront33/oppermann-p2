import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock416

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-416.bin", 416, 32

noncomputable def values : ℕ → State
  | 0 => state416
  | 1 => state417
  | 2 => state418
  | 3 => state419
  | 4 => state420
  | 5 => state421
  | 6 => state422
  | 7 => state423
  | 8 => state424
  | 9 => state425
  | 10 => state426
  | 11 => state427
  | 12 => state428
  | 13 => state429
  | 14 => state430
  | 15 => state431
  | 16 => state432
  | 17 => state433
  | 18 => state434
  | 19 => state435
  | 20 => state436
  | 21 => state437
  | 22 => state438
  | 23 => state439
  | 24 => state440
  | 25 => state441
  | 26 => state442
  | 27 => state443
  | 28 => state444
  | 29 => state445
  | 30 => state446
  | 31 => state447
  | _ => state448

noncomputable def trace : StageTrace 416 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step416
    · exact step417
    · exact step418
    · exact step419
    · exact step420
    · exact step421
    · exact step422
    · exact step423
    · exact step424
    · exact step425
    · exact step426
    · exact step427
    · exact step428
    · exact step429
    · exact step430
    · exact step431
    · exact step432
    · exact step433
    · exact step434
    · exact step435
    · exact step436
    · exact step437
    · exact step438
    · exact step439
    · exact step440
    · exact step441
    · exact step442
    · exact step443
    · exact step444
    · exact step445
    · exact step446
    · exact step447

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock416
