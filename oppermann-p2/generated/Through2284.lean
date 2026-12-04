import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2282
import FiveCheckpoint2284
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2284

def initial : PackedState := FiveCheckpoint2282.packed
def ending : PackedState := FiveCheckpoint2284.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2282 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2282.bin"
def caps2283 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2283.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2282 => caps2282.check s
  | 2283 => caps2283.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2282 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2284
