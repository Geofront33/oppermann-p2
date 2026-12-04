import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2346
import FiveCheckpoint2348
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2348

def initial : PackedState := FiveCheckpoint2346.packed
def ending : PackedState := FiveCheckpoint2348.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2346 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2346.bin"
def caps2347 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2347.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2346 => caps2346.check s
  | 2347 => caps2347.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2346 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2348
