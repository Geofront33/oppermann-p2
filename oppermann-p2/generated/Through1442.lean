import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1440
import FiveCheckpoint1442
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1442

def initial : PackedState := FiveCheckpoint1440.packed
def ending : PackedState := FiveCheckpoint1442.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1440 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1440.bin"
def caps1441 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1441.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1440 => caps1440.check s
  | 1441 => caps1441.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1440 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1442
