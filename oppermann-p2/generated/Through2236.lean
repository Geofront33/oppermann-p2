import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2234
import FiveCheckpoint2236
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2236

def initial : PackedState := FiveCheckpoint2234.packed
def ending : PackedState := FiveCheckpoint2236.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2234 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2234.bin"
def caps2235 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2235.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2234 => caps2234.check s
  | 2235 => caps2235.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2234 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2236
