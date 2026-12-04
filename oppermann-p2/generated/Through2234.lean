import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2232
import FiveCheckpoint2234
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2234

def initial : PackedState := FiveCheckpoint2232.packed
def ending : PackedState := FiveCheckpoint2234.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2232 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2232.bin"
def caps2233 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2233.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2232 => caps2232.check s
  | 2233 => caps2233.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2232 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2234
