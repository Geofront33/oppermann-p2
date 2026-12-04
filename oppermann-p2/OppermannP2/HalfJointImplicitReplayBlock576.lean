import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock576

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-576.bin", 576, 32

noncomputable def values : ℕ → State
  | 0 => state576
  | 1 => state577
  | 2 => state578
  | 3 => state579
  | 4 => state580
  | 5 => state581
  | 6 => state582
  | 7 => state583
  | 8 => state584
  | 9 => state585
  | 10 => state586
  | 11 => state587
  | 12 => state588
  | 13 => state589
  | 14 => state590
  | 15 => state591
  | 16 => state592
  | 17 => state593
  | 18 => state594
  | 19 => state595
  | 20 => state596
  | 21 => state597
  | 22 => state598
  | 23 => state599
  | 24 => state600
  | 25 => state601
  | 26 => state602
  | 27 => state603
  | 28 => state604
  | 29 => state605
  | 30 => state606
  | 31 => state607
  | _ => state608

noncomputable def trace : StageTrace 576 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step576
    · exact step577
    · exact step578
    · exact step579
    · exact step580
    · exact step581
    · exact step582
    · exact step583
    · exact step584
    · exact step585
    · exact step586
    · exact step587
    · exact step588
    · exact step589
    · exact step590
    · exact step591
    · exact step592
    · exact step593
    · exact step594
    · exact step595
    · exact step596
    · exact step597
    · exact step598
    · exact step599
    · exact step600
    · exact step601
    · exact step602
    · exact step603
    · exact step604
    · exact step605
    · exact step606
    · exact step607

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock576
