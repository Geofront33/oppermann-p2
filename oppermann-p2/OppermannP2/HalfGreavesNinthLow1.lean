import OppermannP2.HalfGreavesNinthLow0

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14563485999 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 86799493849 :=
  @joinLow rowCost 1536 0 256 64 72236007850 14563485999 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13840968762 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100640462611 :=
  @joinLow rowCost 1536 0 320 64 86799493849 13840968762 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13419828081 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114060290692 :=
  @joinLow rowCost 1536 0 384 64 100640462611 13419828081 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12858294812 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 126918585504 :=
  @joinLow rowCost 1536 0 448 64 114060290692 12858294812 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Ninth
