import OppermannP2.HalfGreavesSeventeenthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (294849120087, 122044279835) = (296620718027, 129003653662) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 3712 (0,0) = (296620718027, 129003653662) :=
  @joinHigh rowCost 2560 128 3584 (0,0) (294849120087, 122044279835) (296620718027, 129003653662) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (296620718027, 129003653662) = (298314635529, 136172487519) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 3840 (0,0) = (298314635529, 136172487519) :=
  @joinHigh rowCost 2432 128 3712 (0,0) (296620718027, 129003653662) (298314635529, 136172487519) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (298314635529, 136172487519) = (300081655152, 143559821214) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 3968 (0,0) = (300081655152, 143559821214) :=
  @joinHigh rowCost 2304 128 3840 (0,0) (298314635529, 136172487519) (300081655152, 143559821214) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (300081655152, 143559821214) = (302713177029, 151189055965) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 4096 (0,0) = (302713177029, 151189055965) :=
  @joinHigh rowCost 2176 128 3968 (0,0) (300081655152, 143559821214) (302713177029, 151189055965) throughHigh2304 high2176

end OppermannP2.HalfGreaves.Reduced.Seventeenth
