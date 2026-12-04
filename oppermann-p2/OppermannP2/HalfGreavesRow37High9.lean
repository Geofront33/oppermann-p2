import OppermannP2.HalfGreavesRow37High8

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (241094538823, 101413156344) = (242456197275, 105850681127) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 4736 (0,0) = (242456197275, 105850681127) :=
  @joinHigh rowCost 4096 128 4608 (0,0) (241094538823, 101413156344) (242456197275, 105850681127) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (242456197275, 105850681127) = (243813273320, 110396533557) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 4864 (0,0) = (243813273320, 110396533557) :=
  @joinHigh rowCost 3968 128 4736 (0,0) (242456197275, 105850681127) (243813273320, 110396533557) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (243813273320, 110396533557) = (245132487897, 115054303232) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 4992 (0,0) = (245132487897, 115054303232) :=
  @joinHigh rowCost 3840 128 4864 (0,0) (243813273320, 110396533557) (245132487897, 115054303232) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (245132487897, 115054303232) = (246416702637, 119827893684) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 5120 (0,0) = (246416702637, 119827893684) :=
  @joinHigh rowCost 3712 128 4992 (0,0) (245132487897, 115054303232) (246416702637, 119827893684) throughHigh3840 high3712

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
