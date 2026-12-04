import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock480

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-480.bin", 480, 32

noncomputable def values : ℕ → State
  | 0 => state480
  | 1 => state481
  | 2 => state482
  | 3 => state483
  | 4 => state484
  | 5 => state485
  | 6 => state486
  | 7 => state487
  | 8 => state488
  | 9 => state489
  | 10 => state490
  | 11 => state491
  | 12 => state492
  | 13 => state493
  | 14 => state494
  | 15 => state495
  | 16 => state496
  | 17 => state497
  | 18 => state498
  | 19 => state499
  | 20 => state500
  | 21 => state501
  | 22 => state502
  | 23 => state503
  | 24 => state504
  | 25 => state505
  | 26 => state506
  | 27 => state507
  | 28 => state508
  | 29 => state509
  | 30 => state510
  | 31 => state511
  | _ => state512

noncomputable def trace : StageTrace 480 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step480
    · exact step481
    · exact step482
    · exact step483
    · exact step484
    · exact step485
    · exact step486
    · exact step487
    · exact step488
    · exact step489
    · exact step490
    · exact step491
    · exact step492
    · exact step493
    · exact step494
    · exact step495
    · exact step496
    · exact step497
    · exact step498
    · exact step499
    · exact step500
    · exact step501
    · exact step502
    · exact step503
    · exact step504
    · exact step505
    · exact step506
    · exact step507
    · exact step508
    · exact step509
    · exact step510
    · exact step511

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock480
