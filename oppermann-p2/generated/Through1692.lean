import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1690
import FiveCheckpoint1692
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1692

def initial : PackedState := FiveCheckpoint1690.packed
def ending : PackedState := FiveCheckpoint1692.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1690 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1690.bin"
def caps1691 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1691.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1690 => caps1690.check s
  | 1691 => caps1691.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1690 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1692
