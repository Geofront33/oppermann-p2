import OppermannP2.HalfGreavesRow37Arithmetic

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20352723414 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20352723414 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18950759593 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39303483007 :=
  @joinLow rowCost 1536 0 64 64 20352723414 18950759593 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17567324987 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56870807994 :=
  @joinLow rowCost 1536 0 128 64 39303483007 17567324987 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16566755156 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73437563150 :=
  @joinLow rowCost 1536 0 192 64 56870807994 16566755156 throughLow192 low192

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
