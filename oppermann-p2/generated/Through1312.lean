import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1310
import FiveCheckpoint1312
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1312

def initial : PackedState := FiveCheckpoint1310.packed
def ending : PackedState := FiveCheckpoint1312.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1310 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1310.bin"
def caps1311 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1311.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1310 => caps1310.check s
  | 1311 => caps1311.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1310 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1312
