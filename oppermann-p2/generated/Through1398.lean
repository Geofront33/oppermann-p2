import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1396
import FiveCheckpoint1398
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1398

def initial : PackedState := FiveCheckpoint1396.packed
def ending : PackedState := FiveCheckpoint1398.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1396 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1396.bin"
def caps1397 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1397.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1396 => caps1396.check s
  | 1397 => caps1397.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1396 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1398
