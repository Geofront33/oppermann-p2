import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1366
import FiveCheckpoint1368
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1368

def initial : PackedState := FiveCheckpoint1366.packed
def ending : PackedState := FiveCheckpoint1368.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1366 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1366.bin"
def caps1367 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1367.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1366 => caps1366.check s
  | 1367 => caps1367.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1366 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1368
