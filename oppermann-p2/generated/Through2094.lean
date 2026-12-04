import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2092
import FiveCheckpoint2094
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2094

def initial : PackedState := FiveCheckpoint2092.packed
def ending : PackedState := FiveCheckpoint2094.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2092 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2092.bin"
def caps2093 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2093.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2092 => caps2092.check s
  | 2093 => caps2093.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2092 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2094
