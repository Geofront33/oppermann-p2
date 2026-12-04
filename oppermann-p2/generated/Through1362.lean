import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1360
import FiveCheckpoint1362
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1362

def initial : PackedState := FiveCheckpoint1360.packed
def ending : PackedState := FiveCheckpoint1362.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1360 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1360.bin"
def caps1361 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1361.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1360 => caps1360.check s
  | 1361 => caps1361.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1360 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1362
