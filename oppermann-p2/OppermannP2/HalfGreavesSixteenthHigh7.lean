import OppermannP2.HalfGreavesSixteenthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (299061250374, 126158198077) = (300858156856, 133387117278) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 3712 (0,0) = (300858156856, 133387117278) :=
  @joinHigh rowCost 2432 128 3584 (0,0) (299061250374, 126158198077) (300858156856, 133387117278) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (300858156856, 133387117278) = (302576273179, 140837937433) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 3840 (0,0) = (302576273179, 140837937433) :=
  @joinHigh rowCost 2304 128 3712 (0,0) (300858156856, 133387117278) (302576273179, 140837937433) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (302576273179, 140837937433) = (304368535940, 148520538398) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 3968 (0,0) = (304368535940, 148520538398) :=
  @joinHigh rowCost 2176 128 3840 (0,0) (302576273179, 140837937433) (304368535940, 148520538398) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (304368535940, 148520538398) = (307037650987, 156459801571) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 4096 (0,0) = (307037650987, 156459801571) :=
  @joinHigh rowCost 2048 128 3968 (0,0) (304368535940, 148520538398) (307037650987, 156459801571) throughHigh2176 high2048

end OppermannP2.HalfGreaves.Reduced.Sixteenth
