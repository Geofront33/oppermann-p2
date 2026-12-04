import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2230
import FiveCheckpoint2232
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2232

def initial : PackedState := FiveCheckpoint2230.packed
def ending : PackedState := FiveCheckpoint2232.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2230 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2230.bin"
def caps2231 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2231.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2230 => caps2230.check s
  | 2231 => caps2231.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2230 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2232
