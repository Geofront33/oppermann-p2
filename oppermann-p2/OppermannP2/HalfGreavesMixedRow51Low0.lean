import OppermannP2.HalfGreavesMixedRow51Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow51

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20662109050 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20662109050 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19240801485 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39902910535 :=
  @joinLow rowCost 1536 0 64 64 20662109050 19240801485 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17837636294 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57740546829 :=
  @joinLow rowCost 1536 0 128 64 39902910535 17837636294 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16822687199 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74563234028 :=
  @joinLow rowCost 1536 0 192 64 57740546829 16822687199 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15454307507 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 90017541535 :=
  @joinLow rowCost 1536 0 256 64 74563234028 15454307507 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14301127404 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 104318668939 :=
  @joinLow rowCost 1536 0 320 64 90017541535 14301127404 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13518449357 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117837118296 :=
  @joinLow rowCost 1536 0 384 64 104318668939 13518449357 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12639905589 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 130477023885 :=
  @joinLow rowCost 1536 0 448 64 117837118296 12639905589 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11913948389 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 142390972274 :=
  @joinLow rowCost 1536 0 512 64 130477023885 11913948389 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11178827331 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 153569799605 :=
  @joinLow rowCost 1536 0 576 64 142390972274 11178827331 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10528252371 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 164098051976 :=
  @joinLow rowCost 1536 0 640 64 153569799605 10528252371 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9949176908 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 174047228884 :=
  @joinLow rowCost 1536 0 704 64 164098051976 9949176908 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow51
