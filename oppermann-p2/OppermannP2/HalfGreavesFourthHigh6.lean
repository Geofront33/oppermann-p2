import OppermannP2.HalfGreavesFourthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (354014624060, 153522916754) = (357673824119, 164143697614) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 3200 (0,0) = (357673824119, 164143697614) :=
  @joinHigh rowCost 1408 128 3072 (0,0) (354014624060, 153522916754) (357673824119, 164143697614) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (357673824119, 164143697614) = (362382293107, 175223804217) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 3328 (0,0) = (362382293107, 175223804217) :=
  @joinHigh rowCost 1280 128 3200 (0,0) (357673824119, 164143697614) (362382293107, 175223804217) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (362382293107, 175223804217) = (365479053913, 186774789534) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 3456 (0,0) = (365479053913, 186774789534) :=
  @joinHigh rowCost 1152 128 3328 (0,0) (362382293107, 175223804217) (365479053913, 186774789534) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (365479053913, 186774789534) = (369646261546, 198819369539) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 3584 (0,0) = (369646261546, 198819369539) :=
  @joinHigh rowCost 1024 128 3456 (0,0) (365479053913, 186774789534) (369646261546, 198819369539) throughHigh1152 high1024

end OppermannP2.HalfGreaves.Reduced.Fourth
