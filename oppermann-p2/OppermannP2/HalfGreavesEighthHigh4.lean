import OppermannP2.HalfGreavesEighthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (301660229414, 70685116376) = (306117898722, 77364830379) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 2176 (0,0) = (306117898722, 77364830379) :=
  @joinHigh rowCost 2944 128 2048 (0,0) (301660229414, 70685116376) (306117898722, 77364830379) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (306117898722, 77364830379) = (310179260586, 84290678625) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 2304 (0,0) = (310179260586, 84290678625) :=
  @joinHigh rowCost 2816 128 2176 (0,0) (306117898722, 77364830379) (310179260586, 84290678625) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (310179260586, 84290678625) = (313916360928, 91465370919) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 2432 (0,0) = (313916360928, 91465370919) :=
  @joinHigh rowCost 2688 128 2304 (0,0) (310179260586, 84290678625) (313916360928, 91465370919) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (313916360928, 91465370919) = (317283153455, 98892468065) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 2560 (0,0) = (317283153455, 98892468065) :=
  @joinHigh rowCost 2560 128 2432 (0,0) (313916360928, 91465370919) (317283153455, 98892468065) throughHigh2688 high2560

end OppermannP2.HalfGreaves.Reduced.Eighth
