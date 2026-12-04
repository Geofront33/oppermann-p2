import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2216
import FiveCheckpoint2218
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2218

def initial : PackedState := FiveCheckpoint2216.packed
def ending : PackedState := FiveCheckpoint2218.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2216 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2216.bin"
def caps2217 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2217.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2216 => caps2216.check s
  | 2217 => caps2217.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2216 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2218
