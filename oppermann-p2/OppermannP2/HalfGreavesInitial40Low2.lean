import OppermannP2.HalfGreavesInitial40Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 19779380461 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 225758463629 :=
  @joinLow rowCost 1152 0 512 64 205979083168 19779380461 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 19292338650 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 245050802279 :=
  @joinLow rowCost 1152 0 576 64 225758463629 19292338650 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 18306378359 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 263357180638 :=
  @joinLow rowCost 1152 0 640 64 245050802279 18306378359 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 17419113928 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 280776294566 :=
  @joinLow rowCost 1152 0 704 64 263357180638 17419113928 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial40
