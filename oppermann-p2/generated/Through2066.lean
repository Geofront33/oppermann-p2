import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2064
import FiveCheckpoint2066
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2066

def initial : PackedState := FiveCheckpoint2064.packed
def ending : PackedState := FiveCheckpoint2066.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2064 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2064.bin"
def caps2065 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2065.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2064 => caps2064.check s
  | 2065 => caps2065.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2064 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2066
