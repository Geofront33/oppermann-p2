import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2036
import FiveCheckpoint2038
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2038

def initial : PackedState := FiveCheckpoint2036.packed
def ending : PackedState := FiveCheckpoint2038.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2036 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2036.bin"
def caps2037 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2037.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2036 => caps2036.check s
  | 2037 => caps2037.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2036 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2038
