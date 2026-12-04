import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2136
import FiveCheckpoint2138
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2138

def initial : PackedState := FiveCheckpoint2136.packed
def ending : PackedState := FiveCheckpoint2138.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2136 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2136.bin"
def caps2137 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2137.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2136 => caps2136.check s
  | 2137 => caps2137.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2136 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2138
