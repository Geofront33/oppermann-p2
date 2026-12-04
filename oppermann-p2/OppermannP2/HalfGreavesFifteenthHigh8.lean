import OppermannP2.HalfGreavesFifteenthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (311487472015, 162017695040) = (313177348114, 170576193577) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 4224 (0,0) = (313177348114, 170576193577) :=
  @joinHigh rowCost 1792 128 4096 (0,0) (311487472015, 162017695040) (313177348114, 170576193577) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (313177348114, 170576193577) = (315519830496, 179430155442) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 4352 (0,0) = (315519830496, 179430155442) :=
  @joinHigh rowCost 1664 128 4224 (0,0) (313177348114, 170576193577) (315519830496, 179430155442) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (315519830496, 179430155442) = (317583182116, 188611460320) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 4480 (0,0) = (317583182116, 188611460320) :=
  @joinHigh rowCost 1536 128 4352 (0,0) (315519830496, 179430155442) (317583182116, 188611460320) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (317583182116, 188611460320) = (319518299830, 198119183375) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 4608 (0,0) = (319518299830, 198119183375) :=
  @joinHigh rowCost 1408 128 4480 (0,0) (317583182116, 188611460320) (319518299830, 198119183375) throughHigh1536 high1408

end OppermannP2.HalfGreaves.Reduced.Fifteenth
