import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2338
import FiveCheckpoint2340
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2340

def initial : PackedState := FiveCheckpoint2338.packed
def ending : PackedState := FiveCheckpoint2340.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2338 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2338.bin"
def caps2339 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2339.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2338 => caps2338.check s
  | 2339 => caps2339.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2338 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2340
