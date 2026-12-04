import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2248
import FiveCheckpoint2250
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2250

def initial : PackedState := FiveCheckpoint2248.packed
def ending : PackedState := FiveCheckpoint2250.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2248 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2248.bin"
def caps2249 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2249.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2248 => caps2248.check s
  | 2249 => caps2249.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2248 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2250
