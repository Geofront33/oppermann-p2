import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1280
import FiveCheckpoint1282
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1282

def initial : PackedState := FiveCheckpoint1280.packed
def ending : PackedState := FiveCheckpoint1282.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1280 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1280.bin"
def caps1281 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1281.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1280 => caps1280.check s
  | 1281 => caps1281.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1280 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1282
