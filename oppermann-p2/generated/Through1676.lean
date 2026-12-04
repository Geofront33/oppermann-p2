import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1674
import FiveCheckpoint1676
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1676

def initial : PackedState := FiveCheckpoint1674.packed
def ending : PackedState := FiveCheckpoint1676.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1674 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1674.bin"
def caps1675 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1675.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1674 => caps1674.check s
  | 1675 => caps1675.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1674 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1676
