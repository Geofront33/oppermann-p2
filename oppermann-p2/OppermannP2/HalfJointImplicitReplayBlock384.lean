import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock384

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-384.bin", 384, 32

noncomputable def values : ℕ → State
  | 0 => state384
  | 1 => state385
  | 2 => state386
  | 3 => state387
  | 4 => state388
  | 5 => state389
  | 6 => state390
  | 7 => state391
  | 8 => state392
  | 9 => state393
  | 10 => state394
  | 11 => state395
  | 12 => state396
  | 13 => state397
  | 14 => state398
  | 15 => state399
  | 16 => state400
  | 17 => state401
  | 18 => state402
  | 19 => state403
  | 20 => state404
  | 21 => state405
  | 22 => state406
  | 23 => state407
  | 24 => state408
  | 25 => state409
  | 26 => state410
  | 27 => state411
  | 28 => state412
  | 29 => state413
  | 30 => state414
  | 31 => state415
  | _ => state416

noncomputable def trace : StageTrace 384 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step384
    · exact step385
    · exact step386
    · exact step387
    · exact step388
    · exact step389
    · exact step390
    · exact step391
    · exact step392
    · exact step393
    · exact step394
    · exact step395
    · exact step396
    · exact step397
    · exact step398
    · exact step399
    · exact step400
    · exact step401
    · exact step402
    · exact step403
    · exact step404
    · exact step405
    · exact step406
    · exact step407
    · exact step408
    · exact step409
    · exact step410
    · exact step411
    · exact step412
    · exact step413
    · exact step414
    · exact step415

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock384
