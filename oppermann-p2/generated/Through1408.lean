import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1406
import FiveCheckpoint1408
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1408

def initial : PackedState := FiveCheckpoint1406.packed
def ending : PackedState := FiveCheckpoint1408.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1406 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1406.bin"
def caps1407 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1407.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1406 => caps1406.check s
  | 1407 => caps1407.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1406 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1408
