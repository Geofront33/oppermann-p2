import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1292
import FiveCheckpoint1294
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1294

def initial : PackedState := FiveCheckpoint1292.packed
def ending : PackedState := FiveCheckpoint1294.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1292 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1292.bin"
def caps1293 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1293.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1292 => caps1292.check s
  | 1293 => caps1293.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1292 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1294
