import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1604
import FiveCheckpoint1606
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1606

def initial : PackedState := FiveCheckpoint1604.packed
def ending : PackedState := FiveCheckpoint1606.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1604 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1604.bin"
def caps1605 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1605.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1604 => caps1604.check s
  | 1605 => caps1605.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1604 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1606
