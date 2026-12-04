import OppermannP2.HalfGreavesFifteenthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (319518299830, 198119183375) = (321879780470, 207990785137) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 4736 (0,0) = (321879780470, 207990785137) :=
  @joinHigh rowCost 1280 128 4608 (0,0) (319518299830, 198119183375) (321879780470, 207990785137) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (321879780470, 207990785137) = (323451540021, 218232702583) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 4864 (0,0) = (323451540021, 218232702583) :=
  @joinHigh rowCost 1152 128 4736 (0,0) (321879780470, 207990785137) (323451540021, 218232702583) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (323451540021, 218232702583) = (325793631699, 228875996540) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 4992 (0,0) = (325793631699, 228875996540) :=
  @joinHigh rowCost 1024 128 4864 (0,0) (323451540021, 218232702583) (325793631699, 228875996540) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (325793631699, 228875996540) = (327286909786, 239946201158) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 5120 (0,0) = (327286909786, 239946201158) :=
  @joinHigh rowCost 896 128 4992 (0,0) (325793631699, 228875996540) (327286909786, 239946201158) throughHigh1024 high896

end OppermannP2.HalfGreaves.Reduced.Fifteenth
