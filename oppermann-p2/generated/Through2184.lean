import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2182
import FiveCheckpoint2184
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2184

def initial : PackedState := FiveCheckpoint2182.packed
def ending : PackedState := FiveCheckpoint2184.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2182 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2182.bin"
def caps2183 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2183.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2182 => caps2182.check s
  | 2183 => caps2183.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2182 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2184
