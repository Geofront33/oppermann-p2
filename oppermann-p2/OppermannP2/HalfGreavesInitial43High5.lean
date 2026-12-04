import OppermannP2.HalfGreavesInitial43High4

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (457478035214, 232253007547) = (461964773650, 252692380972) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 2688 (0,0) = (461964773650, 252692380972) :=
  @joinHigh rowCost 0 128 2560 (0,0) (457478035214, 232253007547) (461964773650, 252692380972) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial43
