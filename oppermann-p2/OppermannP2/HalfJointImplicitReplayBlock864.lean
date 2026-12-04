import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock864

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-864.bin", 864, 32

noncomputable def values : ℕ → State
  | 0 => state864
  | 1 => state865
  | 2 => state866
  | 3 => state867
  | 4 => state868
  | 5 => state869
  | 6 => state870
  | 7 => state871
  | 8 => state872
  | 9 => state873
  | 10 => state874
  | 11 => state875
  | 12 => state876
  | 13 => state877
  | 14 => state878
  | 15 => state879
  | 16 => state880
  | 17 => state881
  | 18 => state882
  | 19 => state883
  | 20 => state884
  | 21 => state885
  | 22 => state886
  | 23 => state887
  | 24 => state888
  | 25 => state889
  | 26 => state890
  | 27 => state891
  | 28 => state892
  | 29 => state893
  | 30 => state894
  | 31 => state895
  | _ => state896

noncomputable def trace : StageTrace 864 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step864
    · exact step865
    · exact step866
    · exact step867
    · exact step868
    · exact step869
    · exact step870
    · exact step871
    · exact step872
    · exact step873
    · exact step874
    · exact step875
    · exact step876
    · exact step877
    · exact step878
    · exact step879
    · exact step880
    · exact step881
    · exact step882
    · exact step883
    · exact step884
    · exact step885
    · exact step886
    · exact step887
    · exact step888
    · exact step889
    · exact step890
    · exact step891
    · exact step892
    · exact step893
    · exact step894
    · exact step895

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock864
