import OppermannP2.HalfGreavesInitial51Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23691164906 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 146794875791 :=
  @joinLow rowCost 1152 0 256 64 123103710885 23691164906 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22119691543 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 168914567334 :=
  @joinLow rowCost 1152 0 320 64 146794875791 22119691543 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20803093791 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 189717661125 :=
  @joinLow rowCost 1152 0 384 64 168914567334 20803093791 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19948174074 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 209665835199 :=
  @joinLow rowCost 1152 0 448 64 189717661125 19948174074 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial51
