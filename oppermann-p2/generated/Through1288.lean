import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1286
import FiveCheckpoint1288
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1288

def initial : PackedState := FiveCheckpoint1286.packed
def ending : PackedState := FiveCheckpoint1288.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1286 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1286.bin"
def caps1287 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1287.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1286 => caps1286.check s
  | 1287 => caps1287.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1286 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1288
