import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2118
import FiveCheckpoint2120
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2120

def initial : PackedState := FiveCheckpoint2118.packed
def ending : PackedState := FiveCheckpoint2120.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2118 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2118.bin"
def caps2119 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2119.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2118 => caps2118.check s
  | 2119 => caps2119.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2118 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2120
