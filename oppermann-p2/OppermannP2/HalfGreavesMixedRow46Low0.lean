import OppermannP2.HalfGreavesMixedRow46Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow46

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20590637649 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20590637649 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19173779094 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39764416743 :=
  @joinLow rowCost 1536 0 64 64 20590637649 19173779094 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17775135703 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57539552446 :=
  @joinLow rowCost 1536 0 128 64 39764416743 17775135703 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16763444516 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74302996962 :=
  @joinLow rowCost 1536 0 192 64 57539552446 16763444516 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15399703501 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89702700463 :=
  @joinLow rowCost 1536 0 256 64 74302996962 15399703501 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14250521080 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 103953221543 :=
  @joinLow rowCost 1536 0 320 64 89702700463 14250521080 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13470644155 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117423865698 :=
  @joinLow rowCost 1536 0 384 64 103953221543 13470644155 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12595394160 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 130019259858 :=
  @joinLow rowCost 1536 0 448 64 117423865698 12595394160 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11872358388 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 141891618246 :=
  @joinLow rowCost 1536 0 512 64 130019259858 11872358388 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11140393937 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 153032012183 :=
  @joinLow rowCost 1536 0 576 64 141891618246 11140393937 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10492911620 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 163524923803 :=
  @joinLow rowCost 1536 0 640 64 153032012183 10492911620 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9916962224 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173441886027 :=
  @joinLow rowCost 1536 0 704 64 163524923803 9916962224 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow46
