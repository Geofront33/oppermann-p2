import OppermannP2.HalfGreavesMixedRow49Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow49

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20633948933 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20633948933 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19214393657 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39848342590 :=
  @joinLow rowCost 1536 0 64 64 20633948933 19214393657 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17813008836 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57661351426 :=
  @joinLow rowCost 1536 0 128 64 39848342590 17813008836 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16799341090 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74460692516 :=
  @joinLow rowCost 1536 0 192 64 57661351426 16799341090 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15432785360 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89893477876 :=
  @joinLow rowCost 1536 0 256 64 74460692516 15432785360 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14281174730 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 104174652606 :=
  @joinLow rowCost 1536 0 320 64 89893477876 14281174730 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13499591799 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117674244405 :=
  @joinLow rowCost 1536 0 384 64 104174652606 13499591799 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12622334059 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 130296578464 :=
  @joinLow rowCost 1536 0 448 64 117674244405 12622334059 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11897511756 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 142194090220 :=
  @joinLow rowCost 1536 0 512 64 130296578464 11897511756 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11163613327 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 153357703547 :=
  @joinLow rowCost 1536 0 576 64 142194090220 11163613327 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10514229391 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 163871932938 :=
  @joinLow rowCost 1536 0 640 64 153357703547 10514229391 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9936350127 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173808283065 :=
  @joinLow rowCost 1536 0 704 64 163871932938 9936350127 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow49
