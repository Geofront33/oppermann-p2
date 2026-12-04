import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock800

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-800.bin", 800, 32

noncomputable def values : ℕ → State
  | 0 => state800
  | 1 => state801
  | 2 => state802
  | 3 => state803
  | 4 => state804
  | 5 => state805
  | 6 => state806
  | 7 => state807
  | 8 => state808
  | 9 => state809
  | 10 => state810
  | 11 => state811
  | 12 => state812
  | 13 => state813
  | 14 => state814
  | 15 => state815
  | 16 => state816
  | 17 => state817
  | 18 => state818
  | 19 => state819
  | 20 => state820
  | 21 => state821
  | 22 => state822
  | 23 => state823
  | 24 => state824
  | 25 => state825
  | 26 => state826
  | 27 => state827
  | 28 => state828
  | 29 => state829
  | 30 => state830
  | 31 => state831
  | _ => state832

noncomputable def trace : StageTrace 800 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step800
    · exact step801
    · exact step802
    · exact step803
    · exact step804
    · exact step805
    · exact step806
    · exact step807
    · exact step808
    · exact step809
    · exact step810
    · exact step811
    · exact step812
    · exact step813
    · exact step814
    · exact step815
    · exact step816
    · exact step817
    · exact step818
    · exact step819
    · exact step820
    · exact step821
    · exact step822
    · exact step823
    · exact step824
    · exact step825
    · exact step826
    · exact step827
    · exact step828
    · exact step829
    · exact step830
    · exact step831

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock800
