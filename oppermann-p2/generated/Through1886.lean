import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1884
import FiveCheckpoint1886
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1886

def initial : PackedState := FiveCheckpoint1884.packed
def ending : PackedState := FiveCheckpoint1886.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1884 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1884.bin"
def caps1885 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1885.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1884 => caps1884.check s
  | 1885 => caps1885.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1884 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1886
