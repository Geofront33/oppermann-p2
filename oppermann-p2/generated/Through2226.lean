import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2224
import FiveCheckpoint2226
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2226

def initial : PackedState := FiveCheckpoint2224.packed
def ending : PackedState := FiveCheckpoint2226.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2224 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2224.bin"
def caps2225 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2225.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2224 => caps2224.check s
  | 2225 => caps2225.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2224 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2226
