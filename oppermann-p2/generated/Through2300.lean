import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2298
import FiveCheckpoint2300
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2300

def initial : PackedState := FiveCheckpoint2298.packed
def ending : PackedState := FiveCheckpoint2300.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2298 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2298.bin"
def caps2299 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2299.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2298 => caps2298.check s
  | 2299 => caps2299.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2298 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2300
