import OppermannP2.HalfGreavesRow37High9

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (246416702637, 119827893684) = (247690772375, 124721309224) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 5248 (0,0) = (247690772375, 124721309224) :=
  @joinHigh rowCost 3584 128 5120 (0,0) (246416702637, 119827893684) (247690772375, 124721309224) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (247690772375, 124721309224) = (248922931586, 129738759921) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 5376 (0,0) = (248922931586, 129738759921) :=
  @joinHigh rowCost 3456 128 5248 (0,0) (247690772375, 124721309224) (248922931586, 129738759921) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (248922931586, 129738759921) = (250124045890, 134884862945) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 5504 (0,0) = (250124045890, 134884862945) :=
  @joinHigh rowCost 3328 128 5376 (0,0) (248922931586, 129738759921) (250124045890, 134884862945) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (250124045890, 134884862945) = (251313948277, 140164375142) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 5632 (0,0) = (251313948277, 140164375142) :=
  @joinHigh rowCost 3200 128 5504 (0,0) (250124045890, 134884862945) (251313948277, 140164375142) throughHigh3328 high3200

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
