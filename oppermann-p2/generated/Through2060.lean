import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2058
import FiveCheckpoint2060
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2060

def initial : PackedState := FiveCheckpoint2058.packed
def ending : PackedState := FiveCheckpoint2060.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2058 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2058.bin"
def caps2059 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2059.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2058 => caps2058.check s
  | 2059 => caps2059.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2058 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2060
