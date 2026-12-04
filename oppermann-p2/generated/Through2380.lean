import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2378
import FiveCheckpoint2380
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2380

def initial : PackedState := FiveCheckpoint2378.packed
def ending : PackedState := FiveCheckpoint2380.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2378 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2378.bin"
def caps2379 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2379.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2378 => caps2378.check s
  | 2379 => caps2379.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2378 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2380
