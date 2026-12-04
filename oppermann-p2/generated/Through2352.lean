import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2350
import FiveCheckpoint2352
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2352

def initial : PackedState := FiveCheckpoint2350.packed
def ending : PackedState := FiveCheckpoint2352.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2350 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2350.bin"
def caps2351 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2351.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2350 => caps2350.check s
  | 2351 => caps2351.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2350 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2352
