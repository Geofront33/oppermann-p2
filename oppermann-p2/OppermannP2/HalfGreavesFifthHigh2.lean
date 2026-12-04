import OppermannP2.HalfGreavesFifthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (262246684039, 29016835245) = (269095131775, 34267006256) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 1152 (0,0) = (269095131775, 34267006256) :=
  @joinHigh rowCost 3584 128 1024 (0,0) (262246684039, 29016835245) (269095131775, 34267006256) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (269095131775, 34267006256) = (275767371620, 39764898381) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 1280 (0,0) = (275767371620, 39764898381) :=
  @joinHigh rowCost 3456 128 1152 (0,0) (269095131775, 34267006256) (275767371620, 39764898381) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (275767371620, 39764898381) = (284703255281, 45538115767) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 1408 (0,0) = (284703255281, 45538115767) :=
  @joinHigh rowCost 3328 128 1280 (0,0) (275767371620, 39764898381) (284703255281, 45538115767) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (284703255281, 45538115767) = (292568685885, 51611629183) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 1536 (0,0) = (292568685885, 51611629183) :=
  @joinHigh rowCost 3200 128 1408 (0,0) (284703255281, 45538115767) (292568685885, 51611629183) throughHigh3328 high3200

end OppermannP2.HalfGreaves.Reduced.Fifth
