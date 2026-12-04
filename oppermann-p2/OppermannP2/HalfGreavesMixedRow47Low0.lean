import OppermannP2.HalfGreavesMixedRow47Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow47

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20605220419 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20605220419 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19187453646 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39792674065 :=
  @joinLow rowCost 1536 0 64 64 20605220419 19187453646 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17787886746 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57580560811 :=
  @joinLow rowCost 1536 0 128 64 39792674065 17787886746 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16775529195 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74356090006 :=
  @joinLow rowCost 1536 0 192 64 57580560811 16775529195 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15410839095 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89766929101 :=
  @joinLow rowCost 1536 0 256 64 74356090006 15410839095 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14260836996 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 104027766097 :=
  @joinLow rowCost 1536 0 320 64 89766929101 14260836996 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13480382506 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117508148603 :=
  @joinLow rowCost 1536 0 384 64 104027766097 13480382506 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12604452190 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 130112600793 :=
  @joinLow rowCost 1536 0 448 64 117508148603 12604452190 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11880808971 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 141993409764 :=
  @joinLow rowCost 1536 0 512 64 130112600793 11880808971 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11148185634 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 153141595398 :=
  @joinLow rowCost 1536 0 576 64 141993409764 11148185634 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10500052997 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 163641648395 :=
  @joinLow rowCost 1536 0 640 64 153141595398 10500052997 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9923440866 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173565089261 :=
  @joinLow rowCost 1536 0 704 64 163641648395 9923440866 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow47
