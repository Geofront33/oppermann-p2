import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2184
import FiveCheckpoint2186
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2186

def initial : PackedState := FiveCheckpoint2184.packed
def ending : PackedState := FiveCheckpoint2186.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2184 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2184.bin"
def caps2185 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2185.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2184 => caps2184.check s
  | 2185 => caps2185.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2184 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2186
