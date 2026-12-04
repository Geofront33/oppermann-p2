import OppermannP2.HalfGreavesInitial49High0

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (251193287834, 16049908629) = (269491081798, 22029331142) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 640 (0,0) = (269491081798, 22029331142) :=
  @joinHigh rowCost 2816 128 512 (0,0) (251193287834, 16049908629) (269491081798, 22029331142) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (269491081798, 22029331142) = (290969345411, 28465880730) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 768 (0,0) = (290969345411, 28465880730) :=
  @joinHigh rowCost 2688 128 640 (0,0) (269491081798, 22029331142) (290969345411, 28465880730) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (290969345411, 28465880730) = (301398999243, 35385554436) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 896 (0,0) = (301398999243, 35385554436) :=
  @joinHigh rowCost 2560 128 768 (0,0) (290969345411, 28465880730) (301398999243, 35385554436) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (301398999243, 35385554436) = (315766415476, 42835909471) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 1024 (0,0) = (315766415476, 42835909471) :=
  @joinHigh rowCost 2432 128 896 (0,0) (301398999243, 35385554436) (315766415476, 42835909471) throughHigh2560 high2432

end OppermannP2.HalfGreaves.Reduced.Initial49
