import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2034
import FiveCheckpoint2036
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2036

def initial : PackedState := FiveCheckpoint2034.packed
def ending : PackedState := FiveCheckpoint2036.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2034 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2034.bin"
def caps2035 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2035.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2034 => caps2034.check s
  | 2035 => caps2035.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2034 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2036
