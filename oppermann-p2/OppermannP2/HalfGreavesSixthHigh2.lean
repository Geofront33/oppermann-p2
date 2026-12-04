import OppermannP2.HalfGreavesSixthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (257875905972, 28016894499) = (264610212912, 33079297434) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 1152 (0,0) = (264610212912, 33079297434) :=
  @joinHigh rowCost 3712 128 1024 (0,0) (257875905972, 28016894499) (264610212912, 33079297434) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (264610212912, 33079297434) = (271171248759, 38378484151) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 1280 (0,0) = (271171248759, 38378484151) :=
  @joinHigh rowCost 3584 128 1152 (0,0) (264610212912, 33079297434) (271171248759, 38378484151) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (271171248759, 38378484151) = (279958201026, 43940770926) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 1408 (0,0) = (279958201026, 43940770926) :=
  @joinHigh rowCost 3456 128 1280 (0,0) (271171248759, 38378484151) (279958201026, 43940770926) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (279958201026, 43940770926) = (287692541120, 49789894319) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 1536 (0,0) = (287692541120, 49789894319) :=
  @joinHigh rowCost 3328 128 1408 (0,0) (279958201026, 43940770926) (287692541120, 49789894319) throughHigh3456 high3328

end OppermannP2.HalfGreaves.Reduced.Sixth
