import OppermannP2.HalfGreavesSecondHigh3

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc secondCost 2176 128 (333980968280, 88426459177) = (338916245013, 96945466629) := by decide +kernel
theorem throughHigh2176 : highAcc secondCost 2176 2176 (0,0) = (338916245013, 96945466629) :=
  @joinHigh secondCost 2176 128 2048 (0,0) (333980968280, 88426459177) (338916245013, 96945466629) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc secondCost 2048 128 (338916245013, 96945466629) = (343412752792, 105808648734) := by decide +kernel
theorem throughHigh2048 : highAcc secondCost 2048 2304 (0,0) = (343412752792, 105808648734) :=
  @joinHigh secondCost 2048 128 2176 (0,0) (338916245013, 96945466629) (343412752792, 105808648734) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc secondCost 1920 128 (343412752792, 105808648734) = (347550256742, 115023310385) := by decide +kernel
theorem throughHigh1920 : highAcc secondCost 1920 2432 (0,0) = (347550256742, 115023310385) :=
  @joinHigh secondCost 1920 128 2304 (0,0) (343412752792, 105808648734) (347550256742, 115023310385) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc secondCost 1792 128 (347550256742, 115023310385) = (351277777039, 124598205264) := by decide +kernel
theorem throughHigh1792 : highAcc secondCost 1792 2560 (0,0) = (351277777039, 124598205264) :=
  @joinHigh secondCost 1792 128 2432 (0,0) (347550256742, 115023310385) (351277777039, 124598205264) throughHigh1920 high1792

end OppermannP2.HalfGreaves.Reduced.Second
