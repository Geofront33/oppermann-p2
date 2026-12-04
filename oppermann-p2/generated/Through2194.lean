import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2192
import FiveCheckpoint2194
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2194

def initial : PackedState := FiveCheckpoint2192.packed
def ending : PackedState := FiveCheckpoint2194.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2192 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2192.bin"
def caps2193 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2193.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2192 => caps2192.check s
  | 2193 => caps2193.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2192 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2194
