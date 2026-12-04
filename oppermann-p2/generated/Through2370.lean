import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2368
import FiveCheckpoint2370
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2370

def initial : PackedState := FiveCheckpoint2368.packed
def ending : PackedState := FiveCheckpoint2370.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2368 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2368.bin"
def caps2369 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2369.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2368 => caps2368.check s
  | 2369 => caps2369.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2368 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2370
