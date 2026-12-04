import OppermannP2.HalfGreavesInitial39High2

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (442603909415, 127408841686) = (453048309123, 144310644059) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 1664 (0,0) = (453048309123, 144310644059) :=
  @joinHigh rowCost 512 128 1536 (0,0) (442603909415, 127408841686) (453048309123, 144310644059) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (453048309123, 144310644059) = (463131461716, 162286178696) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 1792 (0,0) = (463131461716, 162286178696) :=
  @joinHigh rowCost 384 128 1664 (0,0) (453048309123, 144310644059) (463131461716, 162286178696) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (463131461716, 162286178696) = (471651166872, 181366705741) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 1920 (0,0) = (471651166872, 181366705741) :=
  @joinHigh rowCost 256 128 1792 (0,0) (463131461716, 162286178696) (471651166872, 181366705741) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (471651166872, 181366705741) = (479562415992, 201617538088) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 2048 (0,0) = (479562415992, 201617538088) :=
  @joinHigh rowCost 128 128 1920 (0,0) (471651166872, 181366705741) (479562415992, 201617538088) throughHigh256 high128

end OppermannP2.HalfGreaves.Reduced.Initial39
