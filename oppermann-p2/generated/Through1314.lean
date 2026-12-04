import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1312
import FiveCheckpoint1314
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1314

def initial : PackedState := FiveCheckpoint1312.packed
def ending : PackedState := FiveCheckpoint1314.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1312 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1312.bin"
def caps1313 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1313.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1312 => caps1312.check s
  | 1313 => caps1313.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1312 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1314
