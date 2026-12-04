import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2088
import FiveCheckpoint2090
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2090

def initial : PackedState := FiveCheckpoint2088.packed
def ending : PackedState := FiveCheckpoint2090.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2088 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2088.bin"
def caps2089 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2089.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2088 => caps2088.check s
  | 2089 => caps2089.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2088 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2090
