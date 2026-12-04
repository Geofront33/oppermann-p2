import OppermannP2.HalfGreavesEighthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (346655412404, 211106947853) = (348525874159, 222892800665) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 4224 (0,0) = (348525874159, 222892800665) :=
  @joinHigh rowCost 896 128 4096 (0,0) (346655412404, 211106947853) (348525874159, 222892800665) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (348525874159, 222892800665) = (351185739888, 235168316851) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 4352 (0,0) = (351185739888, 235168316851) :=
  @joinHigh rowCost 768 128 4224 (0,0) (348525874159, 222892800665) (351185739888, 235168316851) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (351185739888, 235168316851) = (353414401451, 247987253957) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 4480 (0,0) = (353414401451, 247987253957) :=
  @joinHigh rowCost 640 128 4352 (0,0) (351185739888, 235168316851) (353414401451, 247987253957) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (353414401451, 247987253957) = (355671706477, 261366384174) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 4608 (0,0) = (355671706477, 261366384174) :=
  @joinHigh rowCost 512 128 4480 (0,0) (353414401451, 247987253957) (355671706477, 261366384174) throughHigh640 high512

end OppermannP2.HalfGreaves.Reduced.Eighth
