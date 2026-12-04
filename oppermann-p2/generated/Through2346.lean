import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2344
import FiveCheckpoint2346
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2346

def initial : PackedState := FiveCheckpoint2344.packed
def ending : PackedState := FiveCheckpoint2346.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2344 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2344.bin"
def caps2345 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2345.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2344 => caps2344.check s
  | 2345 => caps2345.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2344 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2346
