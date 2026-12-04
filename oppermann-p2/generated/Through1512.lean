import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1510
import FiveCheckpoint1512
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1512

def initial : PackedState := FiveCheckpoint1510.packed
def ending : PackedState := FiveCheckpoint1512.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1510 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1510.bin"
def caps1511 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1511.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1510 => caps1510.check s
  | 1511 => caps1511.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1510 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1512
