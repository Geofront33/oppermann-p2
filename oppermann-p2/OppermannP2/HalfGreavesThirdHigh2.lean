import OppermannP2.HalfGreavesThirdHigh1

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (271448322076, 31184475549) = (278537066223, 36843007680) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 1152 (0,0) = (278537066223, 36843007680) :=
  @joinHigh rowCost 3328 128 1024 (0,0) (271448322076, 31184475549) (278537066223, 36843007680) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (278537066223, 36843007680) = (285443419747, 42773467206) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 1280 (0,0) = (285443419747, 42773467206) :=
  @joinHigh rowCost 3200 128 1152 (0,0) (278537066223, 36843007680) (285443419747, 42773467206) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (285443419747, 42773467206) = (294692843185, 49006333357) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 1408 (0,0) = (294692843185, 49006333357) :=
  @joinHigh rowCost 3072 128 1280 (0,0) (285443419747, 42773467206) (294692843185, 49006333357) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (294692843185, 49006333357) = (302834253811, 55569347511) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 1536 (0,0) = (302834253811, 55569347511) :=
  @joinHigh rowCost 2944 128 1408 (0,0) (294692843185, 49006333357) (302834253811, 55569347511) throughHigh3072 high2944

end OppermannP2.HalfGreaves.Reduced.Third
