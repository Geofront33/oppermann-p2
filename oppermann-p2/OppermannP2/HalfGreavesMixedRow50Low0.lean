import OppermannP2.HalfGreavesMixedRow50Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow50

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20648098985 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20648098985 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19227663115 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39875762100 :=
  @joinLow rowCost 1536 0 64 64 20648098985 19227663115 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17825383502 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57701145602 :=
  @joinLow rowCost 1536 0 128 64 39875762100 17825383502 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16811071561 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74512217163 :=
  @joinLow rowCost 1536 0 192 64 57701145602 16811071561 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15443598772 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89955815935 :=
  @joinLow rowCost 1536 0 256 64 74512217163 15443598772 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14291198661 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 104247014596 :=
  @joinLow rowCost 1536 0 320 64 89955815935 14291198661 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13509064172 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117756078768 :=
  @joinLow rowCost 1536 0 384 64 104247014596 13509064172 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12631158445 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 130387237213 :=
  @joinLow rowCost 1536 0 448 64 117756078768 12631158445 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11905763415 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 142293000628 :=
  @joinLow rowCost 1536 0 512 64 130387237213 11905763415 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11171247433 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 153464248061 :=
  @joinLow rowCost 1536 0 576 64 142293000628 11171247433 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10521260834 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 163985508895 :=
  @joinLow rowCost 1536 0 640 64 153464248061 10521260834 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9942775084 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173928283979 :=
  @joinLow rowCost 1536 0 704 64 163985508895 9942775084 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow50
