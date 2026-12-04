import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock448

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-448.bin", 448, 32

noncomputable def values : ℕ → State
  | 0 => state448
  | 1 => state449
  | 2 => state450
  | 3 => state451
  | 4 => state452
  | 5 => state453
  | 6 => state454
  | 7 => state455
  | 8 => state456
  | 9 => state457
  | 10 => state458
  | 11 => state459
  | 12 => state460
  | 13 => state461
  | 14 => state462
  | 15 => state463
  | 16 => state464
  | 17 => state465
  | 18 => state466
  | 19 => state467
  | 20 => state468
  | 21 => state469
  | 22 => state470
  | 23 => state471
  | 24 => state472
  | 25 => state473
  | 26 => state474
  | 27 => state475
  | 28 => state476
  | 29 => state477
  | 30 => state478
  | 31 => state479
  | _ => state480

noncomputable def trace : StageTrace 448 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step448
    · exact step449
    · exact step450
    · exact step451
    · exact step452
    · exact step453
    · exact step454
    · exact step455
    · exact step456
    · exact step457
    · exact step458
    · exact step459
    · exact step460
    · exact step461
    · exact step462
    · exact step463
    · exact step464
    · exact step465
    · exact step466
    · exact step467
    · exact step468
    · exact step469
    · exact step470
    · exact step471
    · exact step472
    · exact step473
    · exact step474
    · exact step475
    · exact step476
    · exact step477
    · exact step478
    · exact step479

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock448
