import OppermannP2.HalfGreavesInitial41High2

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (421013474810, 113969973266) = (430948391605, 128918593444) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 1664 (0,0) = (430948391605, 128918593444) :=
  @joinHigh rowCost 768 128 1536 (0,0) (421013474810, 113969973266) (430948391605, 128918593444) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (430948391605, 128918593444) = (440539683096, 144773187797) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 1792 (0,0) = (440539683096, 144773187797) :=
  @joinHigh rowCost 640 128 1664 (0,0) (430948391605, 128918593444) (440539683096, 144773187797) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (440539683096, 144773187797) = (448643792879, 161552543509) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 1920 (0,0) = (448643792879, 161552543509) :=
  @joinHigh rowCost 512 128 1792 (0,0) (440539683096, 144773187797) (448643792879, 161552543509) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (448643792879, 161552543509) = (456169127407, 179303990760) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 2048 (0,0) = (456169127407, 179303990760) :=
  @joinHigh rowCost 384 128 1920 (0,0) (448643792879, 161552543509) (456169127407, 179303990760) throughHigh512 high384

end OppermannP2.HalfGreaves.Reduced.Initial41
