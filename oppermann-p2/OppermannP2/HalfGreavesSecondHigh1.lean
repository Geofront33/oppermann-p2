import OppermannP2.HalfGreavesSecondHigh0

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc secondCost 3712 128 (219794126854, 12212636015) = (235804696573, 16733316639) := by decide +kernel
theorem throughHigh3712 : highAcc secondCost 3712 640 (0,0) = (235804696573, 16733316639) :=
  @joinHigh secondCost 3712 128 512 (0,0) (219794126854, 12212636015) (235804696573, 16733316639) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc secondCost 3584 128 (235804696573, 16733316639) = (254598177235, 21584392041) := by decide +kernel
theorem throughHigh3584 : highAcc secondCost 3584 768 (0,0) = (254598177235, 21584392041) :=
  @joinHigh secondCost 3584 128 640 (0,0) (235804696573, 16733316639) (254598177235, 21584392041) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc secondCost 3456 128 (254598177235, 21584392041) = (263724124338, 26782701449) := by decide +kernel
theorem throughHigh3456 : highAcc secondCost 3456 896 (0,0) = (263724124338, 26782701449) :=
  @joinHigh secondCost 3456 128 768 (0,0) (254598177235, 21584392041) (263724124338, 26782701449) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc secondCost 3328 128 (263724124338, 26782701449) = (276295613541, 32360657126) := by decide +kernel
theorem throughHigh3328 : highAcc secondCost 3328 1024 (0,0) = (276295613541, 32360657126) :=
  @joinHigh secondCost 3328 128 896 (0,0) (263724124338, 26782701449) (276295613541, 32360657126) throughHigh3456 high3328

end OppermannP2.HalfGreaves.Reduced.Second
