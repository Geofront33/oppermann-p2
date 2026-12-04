import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock992

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-992.bin", 992, 32

noncomputable def values : ℕ → State
  | 0 => state992
  | 1 => state993
  | 2 => state994
  | 3 => state995
  | 4 => state996
  | 5 => state997
  | 6 => state998
  | 7 => state999
  | 8 => state1000
  | 9 => state1001
  | 10 => state1002
  | 11 => state1003
  | 12 => state1004
  | 13 => state1005
  | 14 => state1006
  | 15 => state1007
  | 16 => state1008
  | 17 => state1009
  | 18 => state1010
  | 19 => state1011
  | 20 => state1012
  | 21 => state1013
  | 22 => state1014
  | 23 => state1015
  | 24 => state1016
  | 25 => state1017
  | 26 => state1018
  | 27 => state1019
  | 28 => state1020
  | 29 => state1021
  | 30 => state1022
  | 31 => state1023
  | _ => state1024

noncomputable def trace : StageTrace 992 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step992
    · exact step993
    · exact step994
    · exact step995
    · exact step996
    · exact step997
    · exact step998
    · exact step999
    · exact step1000
    · exact step1001
    · exact step1002
    · exact step1003
    · exact step1004
    · exact step1005
    · exact step1006
    · exact step1007
    · exact step1008
    · exact step1009
    · exact step1010
    · exact step1011
    · exact step1012
    · exact step1013
    · exact step1014
    · exact step1015
    · exact step1016
    · exact step1017
    · exact step1018
    · exact step1019
    · exact step1020
    · exact step1021
    · exact step1022
    · exact step1023

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock992
