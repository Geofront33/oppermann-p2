import OppermannP2.HalfGreavesInitial48Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23580496419 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 144968708402 :=
  @joinLow rowCost 1152 0 256 64 121388211983 23580496419 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22015513622 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 166984222024 :=
  @joinLow rowCost 1152 0 320 64 144968708402 22015513622 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20705564566 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 187689786590 :=
  @joinLow rowCost 1152 0 384 64 166984222024 20705564566 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19856642374 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 207546428964 :=
  @joinLow rowCost 1152 0 448 64 187689786590 19856642374 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial48
