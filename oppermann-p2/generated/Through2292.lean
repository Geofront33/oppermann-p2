import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2290
import FiveCheckpoint2292
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2292

def initial : PackedState := FiveCheckpoint2290.packed
def ending : PackedState := FiveCheckpoint2292.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2290 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2290.bin"
def caps2291 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2291.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2290 => caps2290.check s
  | 2291 => caps2291.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2290 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2292
