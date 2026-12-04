import OppermannP2.HalfGreavesMixedRow44Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow44

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9390338880 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182582585475 :=
  @joinLow rowCost 1536 0 768 64 173192246595 9390338880 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8897100544 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191479686019 :=
  @joinLow rowCost 1536 0 832 64 182582585475 8897100544 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8434725009 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 199914411028 :=
  @joinLow rowCost 1536 0 896 64 191479686019 8434725009 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8028338907 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 207942749935 :=
  @joinLow rowCost 1536 0 960 64 199914411028 8028338907 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7660382813 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 215603132748 :=
  @joinLow rowCost 1536 0 1024 64 207942749935 7660382813 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7305635891 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 222908768639 :=
  @joinLow rowCost 1536 0 1088 64 215603132748 7305635891 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6986649645 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 229895418284 :=
  @joinLow rowCost 1536 0 1152 64 222908768639 6986649645 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6695797752 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 236591216036 :=
  @joinLow rowCost 1536 0 1216 64 229895418284 6695797752 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow44
