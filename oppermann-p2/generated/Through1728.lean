import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1726
import FiveCheckpoint1728
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1728

def initial : PackedState := FiveCheckpoint1726.packed
def ending : PackedState := FiveCheckpoint1728.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1726 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1726.bin"
def caps1727 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1727.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1726 => caps1726.check s
  | 1727 => caps1727.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1726 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1728
