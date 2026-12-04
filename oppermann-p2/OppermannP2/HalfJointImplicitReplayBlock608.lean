import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock608

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-608.bin", 608, 32

noncomputable def values : ℕ → State
  | 0 => state608
  | 1 => state609
  | 2 => state610
  | 3 => state611
  | 4 => state612
  | 5 => state613
  | 6 => state614
  | 7 => state615
  | 8 => state616
  | 9 => state617
  | 10 => state618
  | 11 => state619
  | 12 => state620
  | 13 => state621
  | 14 => state622
  | 15 => state623
  | 16 => state624
  | 17 => state625
  | 18 => state626
  | 19 => state627
  | 20 => state628
  | 21 => state629
  | 22 => state630
  | 23 => state631
  | 24 => state632
  | 25 => state633
  | 26 => state634
  | 27 => state635
  | 28 => state636
  | 29 => state637
  | 30 => state638
  | 31 => state639
  | _ => state640

noncomputable def trace : StageTrace 608 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step608
    · exact step609
    · exact step610
    · exact step611
    · exact step612
    · exact step613
    · exact step614
    · exact step615
    · exact step616
    · exact step617
    · exact step618
    · exact step619
    · exact step620
    · exact step621
    · exact step622
    · exact step623
    · exact step624
    · exact step625
    · exact step626
    · exact step627
    · exact step628
    · exact step629
    · exact step630
    · exact step631
    · exact step632
    · exact step633
    · exact step634
    · exact step635
    · exact step636
    · exact step637
    · exact step638
    · exact step639

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock608
