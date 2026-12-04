import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1548
import FiveCheckpoint1550
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1550

def initial : PackedState := FiveCheckpoint1548.packed
def ending : PackedState := FiveCheckpoint1550.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1548 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1548.bin"
def caps1549 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1549.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1548 => caps1548.check s
  | 1549 => caps1549.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1548 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1550
