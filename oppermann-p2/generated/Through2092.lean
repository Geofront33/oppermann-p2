import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2090
import FiveCheckpoint2092
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2092

def initial : PackedState := FiveCheckpoint2090.packed
def ending : PackedState := FiveCheckpoint2092.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2090 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2090.bin"
def caps2091 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2091.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2090 => caps2090.check s
  | 2091 => caps2091.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2090 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2092
