import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock544

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-544.bin", 544, 32

noncomputable def values : ℕ → State
  | 0 => state544
  | 1 => state545
  | 2 => state546
  | 3 => state547
  | 4 => state548
  | 5 => state549
  | 6 => state550
  | 7 => state551
  | 8 => state552
  | 9 => state553
  | 10 => state554
  | 11 => state555
  | 12 => state556
  | 13 => state557
  | 14 => state558
  | 15 => state559
  | 16 => state560
  | 17 => state561
  | 18 => state562
  | 19 => state563
  | 20 => state564
  | 21 => state565
  | 22 => state566
  | 23 => state567
  | 24 => state568
  | 25 => state569
  | 26 => state570
  | 27 => state571
  | 28 => state572
  | 29 => state573
  | 30 => state574
  | 31 => state575
  | _ => state576

noncomputable def trace : StageTrace 544 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step544
    · exact step545
    · exact step546
    · exact step547
    · exact step548
    · exact step549
    · exact step550
    · exact step551
    · exact step552
    · exact step553
    · exact step554
    · exact step555
    · exact step556
    · exact step557
    · exact step558
    · exact step559
    · exact step560
    · exact step561
    · exact step562
    · exact step563
    · exact step564
    · exact step565
    · exact step566
    · exact step567
    · exact step568
    · exact step569
    · exact step570
    · exact step571
    · exact step572
    · exact step573
    · exact step574
    · exact step575

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock544
