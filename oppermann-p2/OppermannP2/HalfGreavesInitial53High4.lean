import OppermannP2.HalfGreavesInitial53High3

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (352885551390, 99933646678) = (358100183410, 109674881271) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 2176 (0,0) = (358100183410, 109674881271) :=
  @joinHigh rowCost 1792 128 2048 (0,0) (352885551390, 99933646678) (358100183410, 109674881271) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (358100183410, 109674881271) = (362851210497, 119831362771) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 2304 (0,0) = (362851210497, 119831362771) :=
  @joinHigh rowCost 1664 128 2176 (0,0) (358100183410, 109674881271) (362851210497, 119831362771) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (362851210497, 119831362771) = (367222912784, 130414473608) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 2432 (0,0) = (367222912784, 130414473608) :=
  @joinHigh rowCost 1536 128 2304 (0,0) (362851210497, 119831362771) (367222912784, 130414473608) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (367222912784, 130414473608) = (371161424796, 141437590750) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 2560 (0,0) = (371161424796, 141437590750) :=
  @joinHigh rowCost 1408 128 2432 (0,0) (367222912784, 130414473608) (371161424796, 141437590750) throughHigh1536 high1408

end OppermannP2.HalfGreaves.Reduced.Initial53
