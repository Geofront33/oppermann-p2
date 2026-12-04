import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2070
import FiveCheckpoint2072
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2072

def initial : PackedState := FiveCheckpoint2070.packed
def ending : PackedState := FiveCheckpoint2072.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2070 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2070.bin"
def caps2071 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2071.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2070 => caps2070.check s
  | 2071 => caps2071.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2070 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2072
