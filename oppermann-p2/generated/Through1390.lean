import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1388
import FiveCheckpoint1390
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1390

def initial : PackedState := FiveCheckpoint1388.packed
def ending : PackedState := FiveCheckpoint1390.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1388 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1388.bin"
def caps1389 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1389.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1388 => caps1388.check s
  | 1389 => caps1389.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1388 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1390
