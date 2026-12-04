import OppermannP2.HalfGreavesTwelfthLow1

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11617179231 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139413528089 :=
  @joinLow rowCost 1536 0 512 64 127796348858 11617179231 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11163480742 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150577008831 :=
  @joinLow rowCost 1536 0 576 64 139413528089 11163480742 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10757143742 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161334152573 :=
  @joinLow rowCost 1536 0 640 64 150577008831 10757143742 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 10391644358 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 171725796931 :=
  @joinLow rowCost 1536 0 704 64 161334152573 10391644358 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Twelfth
