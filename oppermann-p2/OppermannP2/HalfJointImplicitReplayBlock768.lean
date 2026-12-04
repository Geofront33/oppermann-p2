import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock768

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-768.bin", 768, 32

noncomputable def values : ℕ → State
  | 0 => state768
  | 1 => state769
  | 2 => state770
  | 3 => state771
  | 4 => state772
  | 5 => state773
  | 6 => state774
  | 7 => state775
  | 8 => state776
  | 9 => state777
  | 10 => state778
  | 11 => state779
  | 12 => state780
  | 13 => state781
  | 14 => state782
  | 15 => state783
  | 16 => state784
  | 17 => state785
  | 18 => state786
  | 19 => state787
  | 20 => state788
  | 21 => state789
  | 22 => state790
  | 23 => state791
  | 24 => state792
  | 25 => state793
  | 26 => state794
  | 27 => state795
  | 28 => state796
  | 29 => state797
  | 30 => state798
  | 31 => state799
  | _ => state800

noncomputable def trace : StageTrace 768 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step768
    · exact step769
    · exact step770
    · exact step771
    · exact step772
    · exact step773
    · exact step774
    · exact step775
    · exact step776
    · exact step777
    · exact step778
    · exact step779
    · exact step780
    · exact step781
    · exact step782
    · exact step783
    · exact step784
    · exact step785
    · exact step786
    · exact step787
    · exact step788
    · exact step789
    · exact step790
    · exact step791
    · exact step792
    · exact step793
    · exact step794
    · exact step795
    · exact step796
    · exact step797
    · exact step798
    · exact step799

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock768
