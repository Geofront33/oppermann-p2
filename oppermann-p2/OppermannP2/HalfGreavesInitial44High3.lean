import OppermannP2.HalfGreavesInitial44High2

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (392308010618, 97493551696) = (401565546723, 110095858888) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 1664 (0,0) = (401565546723, 110095858888) :=
  @joinHigh rowCost 1152 128 1536 (0,0) (392308010618, 97493551696) (401565546723, 110095858888) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (401565546723, 110095858888) = (410502886521, 123415769023) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 1792 (0,0) = (410502886521, 123415769023) :=
  @joinHigh rowCost 1024 128 1664 (0,0) (401565546723, 110095858888) (410502886521, 123415769023) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (410502886521, 123415769023) = (418054443364, 137460431026) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 1920 (0,0) = (418054443364, 137460431026) :=
  @joinHigh rowCost 896 128 1792 (0,0) (410502886521, 123415769023) (418054443364, 137460431026) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (418054443364, 137460431026) = (425066686902, 152259680299) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 2048 (0,0) = (425066686902, 152259680299) :=
  @joinHigh rowCost 768 128 1920 (0,0) (418054443364, 137460431026) (425066686902, 152259680299) throughHigh896 high768

end OppermannP2.HalfGreaves.Reduced.Initial44
