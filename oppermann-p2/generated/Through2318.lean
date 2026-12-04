import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2316
import FiveCheckpoint2318
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2318

def initial : PackedState := FiveCheckpoint2316.packed
def ending : PackedState := FiveCheckpoint2318.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2316 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2316.bin"
def caps2317 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2317.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2316 => caps2316.check s
  | 2317 => caps2317.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2316 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2318
