import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2324
import FiveCheckpoint2326
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2326

def initial : PackedState := FiveCheckpoint2324.packed
def ending : PackedState := FiveCheckpoint2326.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2324 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2324.bin"
def caps2325 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2325.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2324 => caps2324.check s
  | 2325 => caps2325.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2324 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2326
