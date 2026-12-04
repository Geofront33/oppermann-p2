import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2104
import FiveCheckpoint2106
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2106

def initial : PackedState := FiveCheckpoint2104.packed
def ending : PackedState := FiveCheckpoint2106.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2104 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2104.bin"
def caps2105 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2105.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2104 => caps2104.check s
  | 2105 => caps2105.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2104 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2106
