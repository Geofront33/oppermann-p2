import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock960

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-960.bin", 960, 32

noncomputable def values : ℕ → State
  | 0 => state960
  | 1 => state961
  | 2 => state962
  | 3 => state963
  | 4 => state964
  | 5 => state965
  | 6 => state966
  | 7 => state967
  | 8 => state968
  | 9 => state969
  | 10 => state970
  | 11 => state971
  | 12 => state972
  | 13 => state973
  | 14 => state974
  | 15 => state975
  | 16 => state976
  | 17 => state977
  | 18 => state978
  | 19 => state979
  | 20 => state980
  | 21 => state981
  | 22 => state982
  | 23 => state983
  | 24 => state984
  | 25 => state985
  | 26 => state986
  | 27 => state987
  | 28 => state988
  | 29 => state989
  | 30 => state990
  | 31 => state991
  | _ => state992

noncomputable def trace : StageTrace 960 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step960
    · exact step961
    · exact step962
    · exact step963
    · exact step964
    · exact step965
    · exact step966
    · exact step967
    · exact step968
    · exact step969
    · exact step970
    · exact step971
    · exact step972
    · exact step973
    · exact step974
    · exact step975
    · exact step976
    · exact step977
    · exact step978
    · exact step979
    · exact step980
    · exact step981
    · exact step982
    · exact step983
    · exact step984
    · exact step985
    · exact step986
    · exact step987
    · exact step988
    · exact step989
    · exact step990
    · exact step991

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock960
