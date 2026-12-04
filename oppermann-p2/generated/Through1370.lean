import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1368
import FiveCheckpoint1370
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1370

def initial : PackedState := FiveCheckpoint1368.packed
def ending : PackedState := FiveCheckpoint1370.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1368 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1368.bin"
def caps1369 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1369.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1368 => caps1368.check s
  | 1369 => caps1369.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1368 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1370
