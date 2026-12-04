import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2202
import FiveCheckpoint2204
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2204

def initial : PackedState := FiveCheckpoint2202.packed
def ending : PackedState := FiveCheckpoint2204.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2202 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2202.bin"
def caps2203 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2203.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2202 => caps2202.check s
  | 2203 => caps2203.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2202 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2204
