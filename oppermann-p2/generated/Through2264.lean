import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2262
import FiveCheckpoint2264
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2264

def initial : PackedState := FiveCheckpoint2262.packed
def ending : PackedState := FiveCheckpoint2264.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2262 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2262.bin"
def caps2263 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2263.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2262 => caps2262.check s
  | 2263 => caps2263.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2262 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2264
