import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1648
import FiveCheckpoint1650
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1650

def initial : PackedState := FiveCheckpoint1648.packed
def ending : PackedState := FiveCheckpoint1650.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1648 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1648.bin"
def caps1649 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1649.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1648 => caps1648.check s
  | 1649 => caps1649.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1648 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1650
