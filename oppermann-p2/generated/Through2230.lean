import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2228
import FiveCheckpoint2230
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2230

def initial : PackedState := FiveCheckpoint2228.packed
def ending : PackedState := FiveCheckpoint2230.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2228 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2228.bin"
def caps2229 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2229.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2228 => caps2228.check s
  | 2229 => caps2229.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2228 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2230
