import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1596
import FiveCheckpoint1598
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1598

def initial : PackedState := FiveCheckpoint1596.packed
def ending : PackedState := FiveCheckpoint1598.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1596 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1596.bin"
def caps1597 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1597.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1596 => caps1596.check s
  | 1597 => caps1597.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1596 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1598
