import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1788
import FiveCheckpoint1790
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1790

def initial : PackedState := FiveCheckpoint1788.packed
def ending : PackedState := FiveCheckpoint1790.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1788 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1788.bin"
def caps1789 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1789.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1788 => caps1788.check s
  | 1789 => caps1789.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1788 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1790
