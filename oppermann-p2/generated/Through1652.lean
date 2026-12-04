import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1650
import FiveCheckpoint1652
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1652

def initial : PackedState := FiveCheckpoint1650.packed
def ending : PackedState := FiveCheckpoint1652.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1650 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1650.bin"
def caps1651 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1651.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1650 => caps1650.check s
  | 1651 => caps1651.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1650 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1652
