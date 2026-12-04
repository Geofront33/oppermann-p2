import OppermannP2.HalfGreavesRow37Low1

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11739344546 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 140244367257 :=
  @joinLow rowCost 1536 0 512 64 128505022711 11739344546 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11020088321 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 151264455578 :=
  @joinLow rowCost 1536 0 576 64 140244367257 11020088321 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10385689400 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161650144978 :=
  @joinLow rowCost 1536 0 640 64 151264455578 10385689400 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9823443314 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 171473588292 :=
  @joinLow rowCost 1536 0 704 64 161650144978 9823443314 throughLow704 low704

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
