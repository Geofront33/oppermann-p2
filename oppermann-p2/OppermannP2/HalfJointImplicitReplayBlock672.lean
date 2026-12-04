import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock672

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-672.bin", 672, 32

noncomputable def values : ℕ → State
  | 0 => state672
  | 1 => state673
  | 2 => state674
  | 3 => state675
  | 4 => state676
  | 5 => state677
  | 6 => state678
  | 7 => state679
  | 8 => state680
  | 9 => state681
  | 10 => state682
  | 11 => state683
  | 12 => state684
  | 13 => state685
  | 14 => state686
  | 15 => state687
  | 16 => state688
  | 17 => state689
  | 18 => state690
  | 19 => state691
  | 20 => state692
  | 21 => state693
  | 22 => state694
  | 23 => state695
  | 24 => state696
  | 25 => state697
  | 26 => state698
  | 27 => state699
  | 28 => state700
  | 29 => state701
  | 30 => state702
  | 31 => state703
  | _ => state704

noncomputable def trace : StageTrace 672 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step672
    · exact step673
    · exact step674
    · exact step675
    · exact step676
    · exact step677
    · exact step678
    · exact step679
    · exact step680
    · exact step681
    · exact step682
    · exact step683
    · exact step684
    · exact step685
    · exact step686
    · exact step687
    · exact step688
    · exact step689
    · exact step690
    · exact step691
    · exact step692
    · exact step693
    · exact step694
    · exact step695
    · exact step696
    · exact step697
    · exact step698
    · exact step699
    · exact step700
    · exact step701
    · exact step702
    · exact step703

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock672
