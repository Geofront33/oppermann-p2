import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1284
import FiveCheckpoint1286
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1286

def initial : PackedState := FiveCheckpoint1284.packed
def ending : PackedState := FiveCheckpoint1286.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1284 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1284.bin"
def caps1285 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1285.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1284 => caps1284.check s
  | 1285 => caps1285.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1284 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1286
