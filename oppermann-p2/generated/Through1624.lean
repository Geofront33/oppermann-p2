import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1622
import FiveCheckpoint1624
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1624

def initial : PackedState := FiveCheckpoint1622.packed
def ending : PackedState := FiveCheckpoint1624.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1622 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1622.bin"
def caps1623 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1623.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1622 => caps1622.check s
  | 1623 => caps1623.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1622 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1624
