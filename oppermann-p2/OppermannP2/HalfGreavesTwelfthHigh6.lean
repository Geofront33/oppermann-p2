import OppermannP2.HalfGreavesTwelfthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (308613033380, 113588392775) = (310907049825, 121053491535) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 3200 (0,0) = (310907049825, 121053491535) :=
  @joinHigh rowCost 2432 128 3072 (0,0) (308613033380, 113588392775) (310907049825, 121053491535) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (310907049825, 121053491535) = (313096232823, 128758252148) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 3328 (0,0) = (313096232823, 128758252148) :=
  @joinHigh rowCost 2304 128 3200 (0,0) (310907049825, 121053491535) (313096232823, 128758252148) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (313096232823, 128758252148) = (315188231592, 136712476859) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 3456 (0,0) = (315188231592, 136712476859) :=
  @joinHigh rowCost 2176 128 3328 (0,0) (313096232823, 128758252148) (315188231592, 136712476859) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (315188231592, 136712476859) = (317186174639, 144926310391) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 3584 (0,0) = (317186174639, 144926310391) :=
  @joinHigh rowCost 2048 128 3456 (0,0) (315188231592, 136712476859) (317186174639, 144926310391) throughHigh2176 high2048

end OppermannP2.HalfGreaves.Reduced.Twelfth
