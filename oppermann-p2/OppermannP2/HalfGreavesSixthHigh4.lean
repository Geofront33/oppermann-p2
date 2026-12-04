import OppermannP2.HalfGreavesSixthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (311715570395, 75950723729) = (316321828679, 83170510095) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 2176 (0,0) = (316321828679, 83170510095) :=
  @joinHigh rowCost 2688 128 2048 (0,0) (311715570395, 75950723729) (316321828679, 83170510095) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (316321828679, 83170510095) = (320518569273, 90664076361) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 2304 (0,0) = (320518569273, 90664076361) :=
  @joinHigh rowCost 2560 128 2176 (0,0) (316321828679, 83170510095) (320518569273, 90664076361) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (320518569273, 90664076361) = (324380239626, 98435295078) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 2432 (0,0) = (324380239626, 98435295078) :=
  @joinHigh rowCost 2432 128 2304 (0,0) (320518569273, 90664076361) (324380239626, 98435295078) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (324380239626, 98435295078) = (327859258570, 106489040497) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 2560 (0,0) = (327859258570, 106489040497) :=
  @joinHigh rowCost 2304 128 2432 (0,0) (324380239626, 98435295078) (327859258570, 106489040497) throughHigh2432 high2304

end OppermannP2.HalfGreaves.Reduced.Sixth
