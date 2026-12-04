import OppermannP2.HalfGreavesEighthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (249557328360, 26166210911) = (256074399592, 30882133093) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 1152 (0,0) = (256074399592, 30882133093) :=
  @joinHigh rowCost 3968 128 1024 (0,0) (249557328360, 26166210911) (256074399592, 30882133093) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (256074399592, 30882133093) = (262423789122, 35814983216) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 1280 (0,0) = (262423789122, 35814983216) :=
  @joinHigh rowCost 3840 128 1152 (0,0) (256074399592, 30882133093) (262423789122, 35814983216) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (262423789122, 35814983216) = (270927291315, 40988757587) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 1408 (0,0) = (270927291315, 40988757587) :=
  @joinHigh rowCost 3712 128 1280 (0,0) (262423789122, 35814983216) (270927291315, 40988757587) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (270927291315, 40988757587) = (278412136568, 46424980702) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 1536 (0,0) = (278412136568, 46424980702) :=
  @joinHigh rowCost 3584 128 1408 (0,0) (270927291315, 40988757587) (278412136568, 46424980702) throughHigh3712 high3584

end OppermannP2.HalfGreaves.Reduced.Eighth
