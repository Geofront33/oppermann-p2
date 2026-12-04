import OppermannP2.HalfGreavesMixedRow48Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow48

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20619656787 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20619656787 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19200991157 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39820647944 :=
  @joinLow rowCost 1536 0 64 64 20619656787 19200991157 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17800510510 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57621158454 :=
  @joinLow rowCost 1536 0 128 64 39820647944 17800510510 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16787494164 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74408652618 :=
  @joinLow rowCost 1536 0 192 64 57621158454 16787494164 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15421865923 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89830518541 :=
  @joinLow rowCost 1536 0 256 64 74408652618 15421865923 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14271054528 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 104101573069 :=
  @joinLow rowCost 1536 0 320 64 89830518541 14271054528 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13490031493 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117591604562 :=
  @joinLow rowCost 1536 0 384 64 104101573069 13490031493 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12613432078 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 130205036640 :=
  @joinLow rowCost 1536 0 448 64 117591604562 12613432078 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11889193530 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 142094230170 :=
  @joinLow rowCost 1536 0 512 64 130205036640 11889193530 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11155925775 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 153250155945 :=
  @joinLow rowCost 1536 0 576 64 142094230170 11155925775 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10507159554 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 163757315499 :=
  @joinLow rowCost 1536 0 640 64 153250155945 10507159554 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9929904490 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173687219989 :=
  @joinLow rowCost 1536 0 704 64 163757315499 9929904490 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow48
