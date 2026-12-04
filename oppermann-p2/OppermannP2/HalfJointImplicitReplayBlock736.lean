import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock736

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-736.bin", 736, 32

noncomputable def values : ℕ → State
  | 0 => state736
  | 1 => state737
  | 2 => state738
  | 3 => state739
  | 4 => state740
  | 5 => state741
  | 6 => state742
  | 7 => state743
  | 8 => state744
  | 9 => state745
  | 10 => state746
  | 11 => state747
  | 12 => state748
  | 13 => state749
  | 14 => state750
  | 15 => state751
  | 16 => state752
  | 17 => state753
  | 18 => state754
  | 19 => state755
  | 20 => state756
  | 21 => state757
  | 22 => state758
  | 23 => state759
  | 24 => state760
  | 25 => state761
  | 26 => state762
  | 27 => state763
  | 28 => state764
  | 29 => state765
  | 30 => state766
  | 31 => state767
  | _ => state768

noncomputable def trace : StageTrace 736 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step736
    · exact step737
    · exact step738
    · exact step739
    · exact step740
    · exact step741
    · exact step742
    · exact step743
    · exact step744
    · exact step745
    · exact step746
    · exact step747
    · exact step748
    · exact step749
    · exact step750
    · exact step751
    · exact step752
    · exact step753
    · exact step754
    · exact step755
    · exact step756
    · exact step757
    · exact step758
    · exact step759
    · exact step760
    · exact step761
    · exact step762
    · exact step763
    · exact step764
    · exact step765
    · exact step766
    · exact step767

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock736
