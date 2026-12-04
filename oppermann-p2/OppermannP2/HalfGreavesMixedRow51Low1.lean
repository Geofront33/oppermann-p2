import OppermannP2.HalfGreavesMixedRow51Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow51

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9430822706 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 183478051590 :=
  @joinLow rowCost 1536 0 768 64 174047228884 9430822706 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8932465087 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 192410516677 :=
  @joinLow rowCost 1536 0 832 64 183478051590 8932465087 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8464674734 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200875191411 :=
  @joinLow rowCost 1536 0 896 64 192410516677 8464674734 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8052708978 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 208927900389 :=
  @joinLow rowCost 1536 0 960 64 200875191411 8052708978 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7678951482 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 216606851871 :=
  @joinLow rowCost 1536 0 1024 64 208927900389 7678951482 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7318141433 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 223924993304 :=
  @joinLow rowCost 1536 0 1088 64 216606851871 7318141433 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6992908114 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 230917901418 :=
  @joinLow rowCost 1536 0 1152 64 223924993304 6992908114 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6695606100 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 237613507518 :=
  @joinLow rowCost 1536 0 1216 64 230917901418 6695606100 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow51
