import OppermannP2.HalfGreavesThirteenthHigh9

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (337056668287, 259579689661) = (339126572824, 272338506325) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 5248 (0,0) = (339126572824, 272338506325) :=
  @joinHigh rowCost 512 128 5120 (0,0) (337056668287, 259579689661) (339126572824, 272338506325) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (339126572824, 272338506325) = (341334433225, 285676691068) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 5376 (0,0) = (341334433225, 285676691068) :=
  @joinHigh rowCost 384 128 5248 (0,0) (339126572824, 272338506325) (341334433225, 285676691068) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (341334433225, 285676691068) = (344411428000, 299673729070) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 5504 (0,0) = (344411428000, 299673729070) :=
  @joinHigh rowCost 256 128 5376 (0,0) (341334433225, 285676691068) (344411428000, 299673729070) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (344411428000, 299673729070) = (347335260568, 314385657342) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 5632 (0,0) = (347335260568, 314385657342) :=
  @joinHigh rowCost 128 128 5504 (0,0) (344411428000, 299673729070) (347335260568, 314385657342) throughHigh256 high128

end OppermannP2.HalfGreaves.Reduced.Thirteenth
