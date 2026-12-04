import OppermannP2.HalfGreavesEleventhHigh7

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (330655931832, 187591181057) = (332449800306, 197794847108) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 4224 (0,0) = (332449800306, 197794847108) :=
  @joinHigh rowCost 1280 128 4096 (0,0) (330655931832, 187591181057) (332449800306, 197794847108) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (332449800306, 197794847108) = (334936435450, 208387530175) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 4352 (0,0) = (334936435450, 208387530175) :=
  @joinHigh rowCost 1152 128 4224 (0,0) (332449800306, 197794847108) (334936435450, 208387530175) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (334936435450, 208387530175) = (337126762554, 219412444300) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 4480 (0,0) = (337126762554, 219412444300) :=
  @joinHigh rowCost 1024 128 4352 (0,0) (334936435450, 208387530175) (337126762554, 219412444300) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (337126762554, 219412444300) = (339180964435, 230874226881) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 4608 (0,0) = (339180964435, 230874226881) :=
  @joinHigh rowCost 896 128 4480 (0,0) (337126762554, 219412444300) (339180964435, 230874226881) throughHigh1024 high896

end OppermannP2.HalfGreaves.Reduced.Eleventh
