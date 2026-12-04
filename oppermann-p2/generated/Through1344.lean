import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1342
import FiveCheckpoint1344
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1344

def initial : PackedState := FiveCheckpoint1342.packed
def ending : PackedState := FiveCheckpoint1344.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1342 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1342.bin"
def caps1343 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1343.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1342 => caps1342.check s
  | 1343 => caps1343.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1342 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1344
