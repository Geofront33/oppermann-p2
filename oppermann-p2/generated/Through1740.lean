import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1738
import FiveCheckpoint1740
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1740

def initial : PackedState := FiveCheckpoint1738.packed
def ending : PackedState := FiveCheckpoint1740.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1738 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1738.bin"
def caps1739 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1739.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1738 => caps1738.check s
  | 1739 => caps1739.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1738 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1740
