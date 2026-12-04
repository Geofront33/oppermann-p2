import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1294
import FiveCheckpoint1296
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1296

def initial : PackedState := FiveCheckpoint1294.packed
def ending : PackedState := FiveCheckpoint1296.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1294 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1294.bin"
def caps1295 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1295.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1294 => caps1294.check s
  | 1295 => caps1295.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1294 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1296
