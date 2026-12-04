import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock928

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-928.bin", 928, 32

noncomputable def values : ℕ → State
  | 0 => state928
  | 1 => state929
  | 2 => state930
  | 3 => state931
  | 4 => state932
  | 5 => state933
  | 6 => state934
  | 7 => state935
  | 8 => state936
  | 9 => state937
  | 10 => state938
  | 11 => state939
  | 12 => state940
  | 13 => state941
  | 14 => state942
  | 15 => state943
  | 16 => state944
  | 17 => state945
  | 18 => state946
  | 19 => state947
  | 20 => state948
  | 21 => state949
  | 22 => state950
  | 23 => state951
  | 24 => state952
  | 25 => state953
  | 26 => state954
  | 27 => state955
  | 28 => state956
  | 29 => state957
  | 30 => state958
  | 31 => state959
  | _ => state960

noncomputable def trace : StageTrace 928 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step928
    · exact step929
    · exact step930
    · exact step931
    · exact step932
    · exact step933
    · exact step934
    · exact step935
    · exact step936
    · exact step937
    · exact step938
    · exact step939
    · exact step940
    · exact step941
    · exact step942
    · exact step943
    · exact step944
    · exact step945
    · exact step946
    · exact step947
    · exact step948
    · exact step949
    · exact step950
    · exact step951
    · exact step952
    · exact step953
    · exact step954
    · exact step955
    · exact step956
    · exact step957
    · exact step958
    · exact step959

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock928
