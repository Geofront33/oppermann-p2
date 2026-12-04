import OppermannP2.HalfGreavesSeventeenthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (173358747942, 7529225983) = (185986802931, 10290420204) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 640 (0,0) = (185986802931, 10290420204) :=
  @joinHigh rowCost 5632 128 512 (0,0) (173358747942, 7529225983) (185986802931, 10290420204) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (185986802931, 10290420204) = (200809829932, 13240196839) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 768 (0,0) = (200809829932, 13240196839) :=
  @joinHigh rowCost 5504 128 640 (0,0) (185986802931, 10290420204) (200809829932, 13240196839) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (200809829932, 13240196839) = (208007760041, 16386619732) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 896 (0,0) = (208007760041, 16386619732) :=
  @joinHigh rowCost 5376 128 768 (0,0) (200809829932, 13240196839) (208007760041, 16386619732) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (208007760041, 16386619732) = (217923300822, 19746713274) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 1024 (0,0) = (217923300822, 19746713274) :=
  @joinHigh rowCost 5248 128 896 (0,0) (208007760041, 16386619732) (217923300822, 19746713274) throughHigh5376 high5248

end OppermannP2.HalfGreaves.Reduced.Seventeenth
