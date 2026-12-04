import OppermannP2.HalfGreavesInitial46High0

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (267575458779, 18270760260) = (287066587133, 25100722772) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 640 (0,0) = (287066587133, 25100722772) :=
  @joinHigh rowCost 2432 128 512 (0,0) (267575458779, 18270760260) (287066587133, 25100722772) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (287066587133, 25100722772) = (309945607068, 32465118881) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 768 (0,0) = (309945607068, 32465118881) :=
  @joinHigh rowCost 2304 128 640 (0,0) (287066587133, 25100722772) (309945607068, 32465118881) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (309945607068, 32465118881) = (321055455716, 40396051028) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 896 (0,0) = (321055455716, 40396051028) :=
  @joinHigh rowCost 2176 128 768 (0,0) (309945607068, 32465118881) (321055455716, 40396051028) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (321055455716, 40396051028) = (336359877355, 48950888428) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 1024 (0,0) = (336359877355, 48950888428) :=
  @joinHigh rowCost 2048 128 896 (0,0) (321055455716, 40396051028) (336359877355, 48950888428) throughHigh2176 high2048

end OppermannP2.HalfGreaves.Reduced.Initial46
