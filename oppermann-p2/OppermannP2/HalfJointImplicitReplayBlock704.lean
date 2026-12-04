import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock704

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-704.bin", 704, 32

noncomputable def values : ℕ → State
  | 0 => state704
  | 1 => state705
  | 2 => state706
  | 3 => state707
  | 4 => state708
  | 5 => state709
  | 6 => state710
  | 7 => state711
  | 8 => state712
  | 9 => state713
  | 10 => state714
  | 11 => state715
  | 12 => state716
  | 13 => state717
  | 14 => state718
  | 15 => state719
  | 16 => state720
  | 17 => state721
  | 18 => state722
  | 19 => state723
  | 20 => state724
  | 21 => state725
  | 22 => state726
  | 23 => state727
  | 24 => state728
  | 25 => state729
  | 26 => state730
  | 27 => state731
  | 28 => state732
  | 29 => state733
  | 30 => state734
  | 31 => state735
  | _ => state736

noncomputable def trace : StageTrace 704 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step704
    · exact step705
    · exact step706
    · exact step707
    · exact step708
    · exact step709
    · exact step710
    · exact step711
    · exact step712
    · exact step713
    · exact step714
    · exact step715
    · exact step716
    · exact step717
    · exact step718
    · exact step719
    · exact step720
    · exact step721
    · exact step722
    · exact step723
    · exact step724
    · exact step725
    · exact step726
    · exact step727
    · exact step728
    · exact step729
    · exact step730
    · exact step731
    · exact step732
    · exact step733
    · exact step734
    · exact step735

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock704
