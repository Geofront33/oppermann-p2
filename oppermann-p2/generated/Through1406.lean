import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1404
import FiveCheckpoint1406
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1406

def initial : PackedState := FiveCheckpoint1404.packed
def ending : PackedState := FiveCheckpoint1406.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1404 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1404.bin"
def caps1405 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1405.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1404 => caps1404.check s
  | 1405 => caps1405.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1404 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1406
