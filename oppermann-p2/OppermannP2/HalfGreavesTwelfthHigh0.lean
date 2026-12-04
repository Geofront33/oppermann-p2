import OppermannP2.HalfGreavesTwelfthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (0, 0) = (136931971875, 1338295046) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 128 (0,0) = (136931971875, 1338295046) :=
  high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (136931971875, 1338295046) = (145349014829, 3572745992) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 256 (0,0) = (145349014829, 3572745992) :=
  @joinHigh rowCost 5376 128 128 (0,0) (136931971875, 1338295046) (145349014829, 3572745992) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (145349014829, 3572745992) = (159653549165, 5989929315) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 384 (0,0) = (159653549165, 5989929315) :=
  @joinHigh rowCost 5248 128 256 (0,0) (145349014829, 3572745992) (159653549165, 5989929315) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (159653549165, 5989929315) = (186491986422, 8735387389) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 512 (0,0) = (186491986422, 8735387389) :=
  @joinHigh rowCost 5120 128 384 (0,0) (159653549165, 5989929315) (186491986422, 8735387389) throughHigh5248 high5120

end OppermannP2.HalfGreaves.Reduced.Twelfth
