import OppermannP2.HalfGreavesInitial52High4

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (378299144504, 147826195742) = (382009332057, 159897204716) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 2688 (0,0) = (382009332057, 159897204716) :=
  @joinHigh rowCost 1152 128 2560 (0,0) (378299144504, 147826195742) (382009332057, 159897204716) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (382009332057, 159897204716) = (385418641756, 172480935060) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 2816 (0,0) = (385418641756, 172480935060) :=
  @joinHigh rowCost 1024 128 2688 (0,0) (382009332057, 159897204716) (385418641756, 172480935060) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (385418641756, 172480935060) = (390096398634, 185620322993) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 2944 (0,0) = (390096398634, 185620322993) :=
  @joinHigh rowCost 896 128 2816 (0,0) (385418641756, 172480935060) (390096398634, 185620322993) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (390096398634, 185620322993) = (394862465298, 199409128514) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 3072 (0,0) = (394862465298, 199409128514) :=
  @joinHigh rowCost 768 128 2944 (0,0) (390096398634, 185620322993) (394862465298, 199409128514) throughHigh896 high768

end OppermannP2.HalfGreaves.Reduced.Initial52
