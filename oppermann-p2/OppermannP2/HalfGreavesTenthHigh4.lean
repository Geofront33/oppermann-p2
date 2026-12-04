import OppermannP2.HalfGreavesTenthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (292233347245, 65951078511) = (296551714387, 72149539380) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 2176 (0,0) = (296551714387, 72149539380) :=
  @joinHigh rowCost 3200 128 2048 (0,0) (292233347245, 65951078511) (296551714387, 72149539380) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (296551714387, 72149539380) = (300486158693, 78570324043) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 2304 (0,0) = (300486158693, 78570324043) :=
  @joinHigh rowCost 3072 128 2176 (0,0) (296551714387, 72149539380) (300486158693, 78570324043) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (300486158693, 78570324043) = (304106474649, 85215233293) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 2432 (0,0) = (304106474649, 85215233293) :=
  @joinHigh rowCost 2944 128 2304 (0,0) (300486158693, 78570324043) (304106474649, 85215233293) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (304106474649, 85215233293) = (307368054909, 92086800152) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 2560 (0,0) = (307368054909, 92086800152) :=
  @joinHigh rowCost 2816 128 2432 (0,0) (304106474649, 85215233293) (307368054909, 92086800152) throughHigh2944 high2816

end OppermannP2.HalfGreaves.Reduced.Tenth
