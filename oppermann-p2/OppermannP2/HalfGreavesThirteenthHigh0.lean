import OppermannP2.HalfGreavesThirteenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (0, 0) = (134888211101, 1298456989) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 128 (0,0) = (134888211101, 1298456989) :=
  high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (134888211101, 1298456989) = (143179626548, 3465948275) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 256 (0,0) = (143179626548, 3465948275) :=
  @joinHigh rowCost 5504 128 128 (0,0) (134888211101, 1298456989) (143179626548, 3465948275) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (143179626548, 3465948275) = (157270660371, 5810129708) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 384 (0,0) = (157270660371, 5810129708) :=
  @joinHigh rowCost 5376 128 256 (0,0) (143179626548, 3465948275) (157270660371, 5810129708) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (157270660371, 5810129708) = (183708523938, 8472007283) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 512 (0,0) = (183708523938, 8472007283) :=
  @joinHigh rowCost 5248 128 384 (0,0) (157270660371, 5810129708) (183708523938, 8472007283) throughHigh5376 high5248

end OppermannP2.HalfGreaves.Reduced.Thirteenth
