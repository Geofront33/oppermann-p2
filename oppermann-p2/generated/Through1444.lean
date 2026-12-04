import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1442
import FiveCheckpoint1444
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1444

def initial : PackedState := FiveCheckpoint1442.packed
def ending : PackedState := FiveCheckpoint1444.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1442 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1442.bin"
def caps1443 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1443.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1442 => caps1442.check s
  | 1443 => caps1443.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1442 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1444
