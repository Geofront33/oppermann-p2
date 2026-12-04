import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1390
import FiveCheckpoint1392
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1392

def initial : PackedState := FiveCheckpoint1390.packed
def ending : PackedState := FiveCheckpoint1392.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1390 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1390.bin"
def caps1391 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1391.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1390 => caps1390.check s
  | 1391 => caps1391.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1390 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1392
