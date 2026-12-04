import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock640

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-640.bin", 640, 32

noncomputable def values : ℕ → State
  | 0 => state640
  | 1 => state641
  | 2 => state642
  | 3 => state643
  | 4 => state644
  | 5 => state645
  | 6 => state646
  | 7 => state647
  | 8 => state648
  | 9 => state649
  | 10 => state650
  | 11 => state651
  | 12 => state652
  | 13 => state653
  | 14 => state654
  | 15 => state655
  | 16 => state656
  | 17 => state657
  | 18 => state658
  | 19 => state659
  | 20 => state660
  | 21 => state661
  | 22 => state662
  | 23 => state663
  | 24 => state664
  | 25 => state665
  | 26 => state666
  | 27 => state667
  | 28 => state668
  | 29 => state669
  | 30 => state670
  | 31 => state671
  | _ => state672

noncomputable def trace : StageTrace 640 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step640
    · exact step641
    · exact step642
    · exact step643
    · exact step644
    · exact step645
    · exact step646
    · exact step647
    · exact step648
    · exact step649
    · exact step650
    · exact step651
    · exact step652
    · exact step653
    · exact step654
    · exact step655
    · exact step656
    · exact step657
    · exact step658
    · exact step659
    · exact step660
    · exact step661
    · exact step662
    · exact step663
    · exact step664
    · exact step665
    · exact step666
    · exact step667
    · exact step668
    · exact step669
    · exact step670
    · exact step671

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock640
