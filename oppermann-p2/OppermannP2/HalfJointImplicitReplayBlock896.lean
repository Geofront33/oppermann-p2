import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock896

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-896.bin", 896, 32

noncomputable def values : ℕ → State
  | 0 => state896
  | 1 => state897
  | 2 => state898
  | 3 => state899
  | 4 => state900
  | 5 => state901
  | 6 => state902
  | 7 => state903
  | 8 => state904
  | 9 => state905
  | 10 => state906
  | 11 => state907
  | 12 => state908
  | 13 => state909
  | 14 => state910
  | 15 => state911
  | 16 => state912
  | 17 => state913
  | 18 => state914
  | 19 => state915
  | 20 => state916
  | 21 => state917
  | 22 => state918
  | 23 => state919
  | 24 => state920
  | 25 => state921
  | 26 => state922
  | 27 => state923
  | 28 => state924
  | 29 => state925
  | 30 => state926
  | 31 => state927
  | _ => state928

noncomputable def trace : StageTrace 896 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step896
    · exact step897
    · exact step898
    · exact step899
    · exact step900
    · exact step901
    · exact step902
    · exact step903
    · exact step904
    · exact step905
    · exact step906
    · exact step907
    · exact step908
    · exact step909
    · exact step910
    · exact step911
    · exact step912
    · exact step913
    · exact step914
    · exact step915
    · exact step916
    · exact step917
    · exact step918
    · exact step919
    · exact step920
    · exact step921
    · exact step922
    · exact step923
    · exact step924
    · exact step925
    · exact step926
    · exact step927

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock896
