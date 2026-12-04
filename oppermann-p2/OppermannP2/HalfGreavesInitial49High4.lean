import OppermannP2.HalfGreavesInitial49High3

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (381692535177, 119165817634) = (387332851444, 130999445920) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 2176 (0,0) = (387332851444, 130999445920) :=
  @joinHigh rowCost 1280 128 2048 (0,0) (381692535177, 119165817634) (387332851444, 130999445920) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (387332851444, 130999445920) = (392471717477, 143380465449) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 2304 (0,0) = (392471717477, 143380465449) :=
  @joinHigh rowCost 1152 128 2176 (0,0) (387332851444, 130999445920) (392471717477, 143380465449) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (392471717477, 143380465449) = (397200293419, 156329250030) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 2432 (0,0) = (397200293419, 156329250030) :=
  @joinHigh rowCost 1024 128 2304 (0,0) (392471717477, 143380465449) (397200293419, 156329250030) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (397200293419, 156329250030) = (401460316616, 169869440458) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 2560 (0,0) = (401460316616, 169869440458) :=
  @joinHigh rowCost 896 128 2432 (0,0) (397200293419, 156329250030) (401460316616, 169869440458) throughHigh1024 high896

end OppermannP2.HalfGreaves.Reduced.Initial49
