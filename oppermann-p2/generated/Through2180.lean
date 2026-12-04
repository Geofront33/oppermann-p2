import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2178
import FiveCheckpoint2180
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2180

def initial : PackedState := FiveCheckpoint2178.packed
def ending : PackedState := FiveCheckpoint2180.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2178 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2178.bin"
def caps2179 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2179.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2178 => caps2178.check s
  | 2179 => caps2179.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2178 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2180
