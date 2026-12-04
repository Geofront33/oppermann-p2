import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1512
import FiveCheckpoint1514
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1514

def initial : PackedState := FiveCheckpoint1512.packed
def ending : PackedState := FiveCheckpoint1514.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1512 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1512.bin"
def caps1513 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1513.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1512 => caps1512.check s
  | 1513 => caps1513.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1512 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1514
