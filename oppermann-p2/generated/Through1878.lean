import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1876
import FiveCheckpoint1878
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1878

def initial : PackedState := FiveCheckpoint1876.packed
def ending : PackedState := FiveCheckpoint1878.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1876 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1876.bin"
def caps1877 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1877.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1876 => caps1876.check s
  | 1877 => caps1877.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1876 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1878
