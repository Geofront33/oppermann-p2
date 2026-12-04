import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1348
import FiveCheckpoint1350
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1350

def initial : PackedState := FiveCheckpoint1348.packed
def ending : PackedState := FiveCheckpoint1350.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1348 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1348.bin"
def caps1349 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1349.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1348 => caps1348.check s
  | 1349 => caps1349.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1348 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1350
