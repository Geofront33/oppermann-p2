import OppermannP2.HalfGreavesSeventeenthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (310517784342, 184372678592) = (312812744400, 193409906616) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 4736 (0,0) = (312812744400, 193409906616) :=
  @joinHigh rowCost 1536 128 4608 (0,0) (310517784342, 184372678592) (312812744400, 193409906616) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (312812744400, 193409906616) = (314340229035, 202768917898) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 4864 (0,0) = (314340229035, 202768917898) :=
  @joinHigh rowCost 1408 128 4736 (0,0) (312812744400, 193409906616) (314340229035, 202768917898) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (314340229035, 202768917898) = (316616346299, 212475686586) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 4992 (0,0) = (316616346299, 212475686586) :=
  @joinHigh rowCost 1280 128 4864 (0,0) (314340229035, 202768917898) (316616346299, 212475686586) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (316616346299, 212475686586) = (318067560215, 222550771533) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 5120 (0,0) = (318067560215, 222550771533) :=
  @joinHigh rowCost 1152 128 4992 (0,0) (316616346299, 212475686586) (318067560215, 222550771533) throughHigh1280 high1152

end OppermannP2.HalfGreaves.Reduced.Seventeenth
