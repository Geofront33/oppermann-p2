import OppermannP2.HalfGreavesInitial43High3

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (434951958690, 160542378368) = (441379295831, 177081630473) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 2176 (0,0) = (441379295831, 177081630473) :=
  @joinHigh rowCost 512 128 2048 (0,0) (434951958690, 160542378368) (441379295831, 177081630473) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (441379295831, 177081630473) = (447235212938, 194511327790) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 2304 (0,0) = (447235212938, 194511327790) :=
  @joinHigh rowCost 384 128 2176 (0,0) (441379295831, 177081630473) (447235212938, 194511327790) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (447235212938, 194511327790) = (452623590176, 212882164054) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 2432 (0,0) = (452623590176, 212882164054) :=
  @joinHigh rowCost 256 128 2304 (0,0) (447235212938, 194511327790) (452623590176, 212882164054) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (452623590176, 212882164054) = (457478035214, 232253007547) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 2560 (0,0) = (457478035214, 232253007547) :=
  @joinHigh rowCost 128 128 2432 (0,0) (452623590176, 212882164054) (457478035214, 232253007547) throughHigh256 high128

end OppermannP2.HalfGreaves.Reduced.Initial43
