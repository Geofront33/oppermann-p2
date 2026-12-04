import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock320

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-320.bin", 320, 32

noncomputable def values : ℕ → State
  | 0 => state320
  | 1 => state321
  | 2 => state322
  | 3 => state323
  | 4 => state324
  | 5 => state325
  | 6 => state326
  | 7 => state327
  | 8 => state328
  | 9 => state329
  | 10 => state330
  | 11 => state331
  | 12 => state332
  | 13 => state333
  | 14 => state334
  | 15 => state335
  | 16 => state336
  | 17 => state337
  | 18 => state338
  | 19 => state339
  | 20 => state340
  | 21 => state341
  | 22 => state342
  | 23 => state343
  | 24 => state344
  | 25 => state345
  | 26 => state346
  | 27 => state347
  | 28 => state348
  | 29 => state349
  | 30 => state350
  | 31 => state351
  | _ => state352

noncomputable def trace : StageTrace 320 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step320
    · exact step321
    · exact step322
    · exact step323
    · exact step324
    · exact step325
    · exact step326
    · exact step327
    · exact step328
    · exact step329
    · exact step330
    · exact step331
    · exact step332
    · exact step333
    · exact step334
    · exact step335
    · exact step336
    · exact step337
    · exact step338
    · exact step339
    · exact step340
    · exact step341
    · exact step342
    · exact step343
    · exact step344
    · exact step345
    · exact step346
    · exact step347
    · exact step348
    · exact step349
    · exact step350
    · exact step351

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock320
