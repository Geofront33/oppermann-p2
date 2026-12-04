import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1290
import FiveCheckpoint1292
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1292

def initial : PackedState := FiveCheckpoint1290.packed
def ending : PackedState := FiveCheckpoint1292.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1290 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1290.bin"
def caps1291 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1291.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1290 => caps1290.check s
  | 1291 => caps1291.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1290 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1292
