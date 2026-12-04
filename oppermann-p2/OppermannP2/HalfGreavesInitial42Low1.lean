import OppermannP2.HalfGreavesInitial42Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23798793148 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 141852187541 :=
  @joinLow rowCost 1152 0 256 64 118053394393 23798793148 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22259190292 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 164111377833 :=
  @joinLow rowCost 1152 0 320 64 141852187541 22259190292 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20979290589 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 185090668422 :=
  @joinLow rowCost 1152 0 384 64 164111377833 20979290589 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20170450696 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 205261119118 :=
  @joinLow rowCost 1152 0 448 64 185090668422 20170450696 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial42
