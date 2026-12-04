import OppermannP2.HalfGreavesInitial45High4

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (437145678093, 208033054657) = (441433005932, 225968877606) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 2688 (0,0) = (441433005932, 225968877606) :=
  @joinHigh rowCost 256 128 2560 (0,0) (437145678093, 208033054657) (441433005932, 225968877606) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (441433005932, 225968877606) = (445372652695, 244843513025) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 2816 (0,0) = (445372652695, 244843513025) :=
  @joinHigh rowCost 128 128 2688 (0,0) (441433005932, 225968877606) (445372652695, 244843513025) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (445372652695, 244843513025) = (450778060643, 264752900964) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 2944 (0,0) = (450778060643, 264752900964) :=
  @joinHigh rowCost 0 128 2816 (0,0) (445372652695, 244843513025) (450778060643, 264752900964) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial45
