import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2134
import FiveCheckpoint2136
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2136

def initial : PackedState := FiveCheckpoint2134.packed
def ending : PackedState := FiveCheckpoint2136.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2134 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2134.bin"
def caps2135 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2135.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2134 => caps2134.check s
  | 2135 => caps2135.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2134 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2136
