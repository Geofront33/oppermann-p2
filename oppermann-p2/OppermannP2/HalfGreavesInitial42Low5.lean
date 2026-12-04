import OppermannP2.HalfGreavesInitial42Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 12477364675 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 407228035556 :=
  @joinLow rowCost 1152 0 1280 64 394750670881 12477364675 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 12094076816 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 419322112372 :=
  @joinLow rowCost 1152 0 1344 64 407228035556 12094076816 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 11755951837 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 431078064209 :=
  @joinLow rowCost 1152 0 1408 64 419322112372 11755951837 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 11411247163 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 442489311372 :=
  @joinLow rowCost 1152 0 1472 64 431078064209 11411247163 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial42
