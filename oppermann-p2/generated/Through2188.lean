import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2186
import FiveCheckpoint2188
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2188

def initial : PackedState := FiveCheckpoint2186.packed
def ending : PackedState := FiveCheckpoint2188.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2186 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2186.bin"
def caps2187 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2187.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2186 => caps2186.check s
  | 2187 => caps2187.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2186 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2188
