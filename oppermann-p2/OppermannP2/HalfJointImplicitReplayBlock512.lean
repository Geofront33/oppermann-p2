import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock512

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-512.bin", 512, 32

noncomputable def values : ℕ → State
  | 0 => state512
  | 1 => state513
  | 2 => state514
  | 3 => state515
  | 4 => state516
  | 5 => state517
  | 6 => state518
  | 7 => state519
  | 8 => state520
  | 9 => state521
  | 10 => state522
  | 11 => state523
  | 12 => state524
  | 13 => state525
  | 14 => state526
  | 15 => state527
  | 16 => state528
  | 17 => state529
  | 18 => state530
  | 19 => state531
  | 20 => state532
  | 21 => state533
  | 22 => state534
  | 23 => state535
  | 24 => state536
  | 25 => state537
  | 26 => state538
  | 27 => state539
  | 28 => state540
  | 29 => state541
  | 30 => state542
  | 31 => state543
  | _ => state544

noncomputable def trace : StageTrace 512 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step512
    · exact step513
    · exact step514
    · exact step515
    · exact step516
    · exact step517
    · exact step518
    · exact step519
    · exact step520
    · exact step521
    · exact step522
    · exact step523
    · exact step524
    · exact step525
    · exact step526
    · exact step527
    · exact step528
    · exact step529
    · exact step530
    · exact step531
    · exact step532
    · exact step533
    · exact step534
    · exact step535
    · exact step536
    · exact step537
    · exact step538
    · exact step539
    · exact step540
    · exact step541
    · exact step542
    · exact step543

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock512
