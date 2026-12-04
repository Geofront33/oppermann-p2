import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1490
import FiveCheckpoint1492
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1492

def initial : PackedState := FiveCheckpoint1490.packed
def ending : PackedState := FiveCheckpoint1492.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1490 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1490.bin"
def caps1491 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1491.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1490 => caps1490.check s
  | 1491 => caps1491.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1490 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1492
