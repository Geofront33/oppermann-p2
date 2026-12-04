import OppermannP2.HalfGreavesInitial53High0

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (232235303846, 13667605154) = (249152132228, 18739704882) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 640 (0,0) = (249152132228, 18739704882) :=
  @joinHigh rowCost 3328 128 512 (0,0) (232235303846, 13667605154) (249152132228, 18739704882) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (249152132228, 18739704882) = (269009394814, 24189198088) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 768 (0,0) = (269009394814, 24189198088) :=
  @joinHigh rowCost 3200 128 640 (0,0) (249152132228, 18739704882) (269009394814, 24189198088) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (269009394814, 24189198088) = (278651904961, 30036188964) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 896 (0,0) = (278651904961, 30036188964) :=
  @joinHigh rowCost 3072 128 768 (0,0) (269009394814, 24189198088) (278651904961, 30036188964) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (278651904961, 30036188964) = (291934987893, 36318563635) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 1024 (0,0) = (291934987893, 36318563635) :=
  @joinHigh rowCost 2944 128 896 (0,0) (278651904961, 30036188964) (291934987893, 36318563635) throughHigh3072 high2944

end OppermannP2.HalfGreaves.Reduced.Initial53
