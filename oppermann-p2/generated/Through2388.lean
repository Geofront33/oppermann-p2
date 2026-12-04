import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2386
import FiveCheckpoint2388
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2388

def initial : PackedState := FiveCheckpoint2386.packed
def ending : PackedState := FiveCheckpoint2388.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2386 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2386.bin"
def caps2387 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2387.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2386 => caps2386.check s
  | 2387 => caps2387.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2386 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2388
