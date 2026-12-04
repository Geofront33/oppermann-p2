import OppermannP2.HalfJointImplicitTrace
import OppermannP2.HalfJointImplicitDenseReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock352

open LegendreP2.Joint.Packed (State)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

implicitDenseStages% "joint-implicit15-dense-352.bin", 352, 32

noncomputable def values : ℕ → State
  | 0 => state352
  | 1 => state353
  | 2 => state354
  | 3 => state355
  | 4 => state356
  | 5 => state357
  | 6 => state358
  | 7 => state359
  | 8 => state360
  | 9 => state361
  | 10 => state362
  | 11 => state363
  | 12 => state364
  | 13 => state365
  | 14 => state366
  | 15 => state367
  | 16 => state368
  | 17 => state369
  | 18 => state370
  | 19 => state371
  | 20 => state372
  | 21 => state373
  | 22 => state374
  | 23 => state375
  | 24 => state376
  | 25 => state377
  | 26 => state378
  | 27 => state379
  | 28 => state380
  | 29 => state381
  | 30 => state382
  | 31 => state383
  | _ => state384

noncomputable def trace : StageTrace 352 32 where
  state := values
  step := by
    intro i hi
    interval_cases i
    · exact step352
    · exact step353
    · exact step354
    · exact step355
    · exact step356
    · exact step357
    · exact step358
    · exact step359
    · exact step360
    · exact step361
    · exact step362
    · exact step363
    · exact step364
    · exact step365
    · exact step366
    · exact step367
    · exact step368
    · exact step369
    · exact step370
    · exact step371
    · exact step372
    · exact step373
    · exact step374
    · exact step375
    · exact step376
    · exact step377
    · exact step378
    · exact step379
    · exact step380
    · exact step381
    · exact step382
    · exact step383

#print axioms trace

end OppermannP2.HalfJoint.ImplicitJoint.ReplayBlock352
