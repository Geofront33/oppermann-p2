import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1592
import FiveCheckpoint1594
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1594

def initial : PackedState := FiveCheckpoint1592.packed
def ending : PackedState := FiveCheckpoint1594.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1592 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1592.bin"
def caps1593 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1593.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1592 => caps1592.check s
  | 1593 => caps1593.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1592 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1594
