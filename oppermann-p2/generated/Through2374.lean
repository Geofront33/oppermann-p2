import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2372
import FiveCheckpoint2374
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2374

def initial : PackedState := FiveCheckpoint2372.packed
def ending : PackedState := FiveCheckpoint2374.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2372 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2372.bin"
def caps2373 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2373.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2372 => caps2372.check s
  | 2373 => caps2373.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2372 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2374
