import OppermannP2.HalfGreavesInitial44Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23626512766 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 142712683905 :=
  @joinLow rowCost 1152 0 256 64 119086171139 23626512766 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22074354462 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 164787038367 :=
  @joinLow rowCost 1152 0 320 64 142712683905 22074354462 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20779759363 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 185566797730 :=
  @joinLow rowCost 1152 0 384 64 164787038367 20779759363 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19949674000 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 205516471730 :=
  @joinLow rowCost 1152 0 448 64 185566797730 19949674000 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial44
