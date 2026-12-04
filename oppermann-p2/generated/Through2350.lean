import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2348
import FiveCheckpoint2350
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2350

def initial : PackedState := FiveCheckpoint2348.packed
def ending : PackedState := FiveCheckpoint2350.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2348 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2348.bin"
def caps2349 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2349.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2348 => caps2348.check s
  | 2349 => caps2349.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2348 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2350
