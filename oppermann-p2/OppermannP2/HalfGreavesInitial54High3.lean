import OppermannP2.HalfGreavesInitial54High2

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (319658379022, 62420661241) = (327201556589, 70214234813) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 1664 (0,0) = (327201556589, 70214234813) :=
  @joinHigh rowCost 2432 128 1536 (0,0) (319658379022, 62420661241) (327201556589, 70214234813) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (327201556589, 70214234813) = (334483833462, 78386980682) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 1792 (0,0) = (334483833462, 78386980682) :=
  @joinHigh rowCost 2304 128 1664 (0,0) (327201556589, 70214234813) (334483833462, 78386980682) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (334483833462, 78386980682) = (340636953852, 86932853855) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 1920 (0,0) = (340636953852, 86932853855) :=
  @joinHigh rowCost 2176 128 1792 (0,0) (334483833462, 78386980682) (340636953852, 86932853855) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (340636953852, 86932853855) = (346350633772, 95858541144) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 2048 (0,0) = (346350633772, 95858541144) :=
  @joinHigh rowCost 2048 128 1920 (0,0) (340636953852, 86932853855) (346350633772, 95858541144) throughHigh2176 high2048

end OppermannP2.HalfGreaves.Reduced.Initial54
