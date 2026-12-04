import OppermannP2.HalfGreavesMixedRow44Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow44

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20561023988 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20561023988 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19146010670 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39707034658 :=
  @joinLow rowCost 1536 0 64 64 20561023988 19146010670 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17749244345 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57456279003 :=
  @joinLow rowCost 1536 0 128 64 39707034658 17749244345 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16738909436 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74195188439 :=
  @joinLow rowCost 1536 0 192 64 57456279003 16738909436 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15377100601 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89572289040 :=
  @joinLow rowCost 1536 0 256 64 74195188439 15377100601 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14229589972 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 103801879012 :=
  @joinLow rowCost 1536 0 320 64 89572289040 14229589972 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13450896763 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117252775775 :=
  @joinLow rowCost 1536 0 384 64 103801879012 13450896763 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12577043033 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 129829818808 :=
  @joinLow rowCost 1536 0 448 64 117252775775 12577043033 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11855260979 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 141685079787 :=
  @joinLow rowCost 1536 0 512 64 129829818808 11855260979 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11124660715 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 152809740502 :=
  @joinLow rowCost 1536 0 576 64 141685079787 11124660715 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10478533001 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 163288273503 :=
  @joinLow rowCost 1536 0 640 64 152809740502 10478533001 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9903973092 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173192246595 :=
  @joinLow rowCost 1536 0 704 64 163288273503 9903973092 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow44
