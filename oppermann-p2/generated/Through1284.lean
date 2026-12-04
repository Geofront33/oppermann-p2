import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1282
import FiveCheckpoint1284
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1284

def initial : PackedState := FiveCheckpoint1282.packed
def ending : PackedState := FiveCheckpoint1284.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1282 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1282.bin"
def caps1283 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1283.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1282 => caps1282.check s
  | 1283 => caps1283.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1282 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1284
