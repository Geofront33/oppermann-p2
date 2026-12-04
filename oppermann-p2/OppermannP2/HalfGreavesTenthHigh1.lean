import OppermannP2.HalfGreavesTenthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (192319860998, 9300383744) = (206329109502, 12724029188) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 640 (0,0) = (206329109502, 12724029188) :=
  @joinHigh rowCost 4736 128 512 (0,0) (192319860998, 9300383744) (206329109502, 12724029188) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (206329109502, 12724029188) = (222773405080, 16388103746) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 768 (0,0) = (222773405080, 16388103746) :=
  @joinHigh rowCost 4608 128 640 (0,0) (206329109502, 12724029188) (222773405080, 16388103746) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (222773405080, 16388103746) = (230758608796, 20303676144) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 896 (0,0) = (230758608796, 20303676144) :=
  @joinHigh rowCost 4480 128 768 (0,0) (222773405080, 16388103746) (230758608796, 20303676144) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (230758608796, 20303676144) = (241758661849, 24493187569) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 1024 (0,0) = (241758661849, 24493187569) :=
  @joinHigh rowCost 4352 128 896 (0,0) (230758608796, 20303676144) (241758661849, 24493187569) throughHigh4480 high4352

end OppermannP2.HalfGreaves.Reduced.Tenth
