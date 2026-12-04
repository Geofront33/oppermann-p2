import OppermannP2.HalfGreavesInitial45High3

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (415620760526, 144608689301) = (421762438239, 159303362369) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 2176 (0,0) = (421762438239, 159303362369) :=
  @joinHigh rowCost 768 128 2048 (0,0) (415620760526, 144608689301) (421762438239, 159303362369) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (421762438239, 159303362369) = (427358092363, 174746632389) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 2304 (0,0) = (427358092363, 174746632389) :=
  @joinHigh rowCost 640 128 2176 (0,0) (421762438239, 159303362369) (427358092363, 174746632389) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (427358092363, 174746632389) = (432506986168, 190975556877) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 2432 (0,0) = (432506986168, 190975556877) :=
  @joinHigh rowCost 512 128 2304 (0,0) (427358092363, 174746632389) (432506986168, 190975556877) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (432506986168, 190975556877) = (437145678093, 208033054657) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 2560 (0,0) = (437145678093, 208033054657) :=
  @joinHigh rowCost 384 128 2432 (0,0) (432506986168, 190975556877) (437145678093, 208033054657) throughHigh512 high384

end OppermannP2.HalfGreaves.Reduced.Initial45
