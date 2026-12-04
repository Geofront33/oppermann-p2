import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock832

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-832.bin", 832, 32

noncomputable def values : ℕ → State
  | 0 => state832
  | 1 => state833
  | 2 => state834
  | 3 => state835
  | 4 => state836
  | 5 => state837
  | 6 => state838
  | 7 => state839
  | 8 => state840
  | 9 => state841
  | 10 => state842
  | 11 => state843
  | 12 => state844
  | 13 => state845
  | 14 => state846
  | 15 => state847
  | 16 => state848
  | 17 => state849
  | 18 => state850
  | 19 => state851
  | 20 => state852
  | 21 => state853
  | 22 => state854
  | 23 => state855
  | 24 => state856
  | 25 => state857
  | 26 => state858
  | 27 => state859
  | 28 => state860
  | 29 => state861
  | 30 => state862
  | 31 => state863
  | _ => state864

noncomputable def trace : StageTrace 832 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step832
    · exact step833
    · exact step834
    · exact step835
    · exact step836
    · exact step837
    · exact step838
    · exact step839
    · exact step840
    · exact step841
    · exact step842
    · exact step843
    · exact step844
    · exact step845
    · exact step846
    · exact step847
    · exact step848
    · exact step849
    · exact step850
    · exact step851
    · exact step852
    · exact step853
    · exact step854
    · exact step855
    · exact step856
    · exact step857
    · exact step858
    · exact step859
    · exact step860
    · exact step861
    · exact step862
    · exact step863

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock832
