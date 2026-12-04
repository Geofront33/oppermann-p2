import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1740
import FiveCheckpoint1742
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1742

def initial : PackedState := FiveCheckpoint1740.packed
def ending : PackedState := FiveCheckpoint1742.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1740 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1740.bin"
def caps1741 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1741.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1740 => caps1740.check s
  | 1741 => caps1741.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1740 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1742
