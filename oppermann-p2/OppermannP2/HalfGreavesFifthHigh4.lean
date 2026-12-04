import OppermannP2.HalfGreavesFifthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (316998885147, 78808242304) = (321683215606, 86323191192) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 2176 (0,0) = (321683215606, 86323191192) :=
  @joinHigh rowCost 2560 128 2048 (0,0) (316998885147, 78808242304) (321683215606, 86323191192) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (321683215606, 86323191192) = (325951087396, 94127435100) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 2304 (0,0) = (325951087396, 94127435100) :=
  @joinHigh rowCost 2432 128 2176 (0,0) (321683215606, 86323191192) (325951087396, 94127435100) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (325951087396, 94127435100) = (329878209789, 102225546833) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 2432 (0,0) = (329878209789, 102225546833) :=
  @joinHigh rowCost 2304 128 2304 (0,0) (325951087396, 94127435100) (329878209789, 102225546833) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (329878209789, 102225546833) = (333416195156, 110623191543) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 2560 (0,0) = (333416195156, 110623191543) :=
  @joinHigh rowCost 2176 128 2432 (0,0) (329878209789, 102225546833) (333416195156, 110623191543) throughHigh2304 high2176

end OppermannP2.HalfGreaves.Reduced.Fifth
