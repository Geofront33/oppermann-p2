import OppermannP2.HalfGreavesMixedRow45Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow45

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20575906258 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20575906258 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19159965467 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39735871725 :=
  @joinLow rowCost 1536 0 64 64 20575906258 19159965467 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17762255527 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57498127252 :=
  @joinLow rowCost 1536 0 128 64 39735871725 17762255527 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16751238490 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74249365742 :=
  @joinLow rowCost 1536 0 192 64 57498127252 16751238490 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15388457796 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89637823538 :=
  @joinLow rowCost 1536 0 256 64 74249365742 15388457796 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14240105742 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 103877929280 :=
  @joinLow rowCost 1536 0 320 64 89637823538 14240105742 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13460815780 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117338745060 :=
  @joinLow rowCost 1536 0 384 64 103877929280 13460815780 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12586257802 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 129925002862 :=
  @joinLow rowCost 1536 0 448 64 117338745060 12586257802 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11863842208 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 141788845070 :=
  @joinLow rowCost 1536 0 512 64 129925002862 11863842208 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11132551852 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 152921396922 :=
  @joinLow rowCost 1536 0 576 64 141788845070 11132551852 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10485737509 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 163407134431 :=
  @joinLow rowCost 1536 0 640 64 152921396922 10485737509 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9910471793 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173317606224 :=
  @joinLow rowCost 1536 0 704 64 163407134431 9910471793 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow45
