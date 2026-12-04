import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1466
import FiveCheckpoint1468
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1468

def initial : PackedState := FiveCheckpoint1466.packed
def ending : PackedState := FiveCheckpoint1468.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1466 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1466.bin"
def caps1467 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1467.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1466 => caps1466.check s
  | 1467 => caps1467.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1466 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1468
