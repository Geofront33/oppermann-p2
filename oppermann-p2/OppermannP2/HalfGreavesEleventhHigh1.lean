import OppermannP2.HalfGreavesEleventhHigh0

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (189361093905, 9011245857) = (203154815509, 12326490633) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 640 (0,0) = (203154815509, 12326490633) :=
  @joinHigh rowCost 4864 128 512 (0,0) (189361093905, 9011245857) (203154815509, 12326490633) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (203154815509, 12326490633) = (219346121925, 15873546406) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 768 (0,0) = (219346121925, 15873546406) :=
  @joinHigh rowCost 4736 128 640 (0,0) (203154815509, 12326490633) (219346121925, 15873546406) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (219346121925, 15873546406) = (227208476353, 19662965067) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 896 (0,0) = (227208476353, 19662965067) :=
  @joinHigh rowCost 4608 128 768 (0,0) (219346121925, 15873546406) (227208476353, 19662965067) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (227208476353, 19662965067) = (238039297820, 23716269866) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 1024 (0,0) = (238039297820, 23716269866) :=
  @joinHigh rowCost 4480 128 896 (0,0) (227208476353, 19662965067) (238039297820, 23716269866) throughHigh4608 high4480

end OppermannP2.HalfGreaves.Reduced.Eleventh
