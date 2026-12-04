import OppermannP2.HalfGreavesFourthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (212215019032, 11368060484) = (227673500140, 15569649245) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 640 (0,0) = (227673500140, 15569649245) :=
  @joinHigh rowCost 3968 128 512 (0,0) (212215019032, 11368060484) (227673500140, 15569649245) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (227673500140, 15569649245) = (245818929744, 20074965311) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 768 (0,0) = (245818929744, 20074965311) :=
  @joinHigh rowCost 3840 128 640 (0,0) (227673500140, 15569649245) (245818929744, 20074965311) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (245818929744, 20074965311) = (254630189016, 24899069123) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 896 (0,0) = (254630189016, 24899069123) :=
  @joinHigh rowCost 3712 128 768 (0,0) (245818929744, 20074965311) (254630189016, 24899069123) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (254630189016, 24899069123) = (266768178592, 30071345796) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 1024 (0,0) = (266768178592, 30071345796) :=
  @joinHigh rowCost 3584 128 896 (0,0) (254630189016, 24899069123) (266768178592, 30071345796) throughHigh3712 high3584

end OppermannP2.HalfGreaves.Reduced.Fourth
