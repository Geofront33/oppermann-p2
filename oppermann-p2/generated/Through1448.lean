import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1446
import FiveCheckpoint1448
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1448

def initial : PackedState := FiveCheckpoint1446.packed
def ending : PackedState := FiveCheckpoint1448.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1446 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1446.bin"
def caps1447 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1447.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1446 => caps1446.check s
  | 1447 => caps1447.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1446 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1448
