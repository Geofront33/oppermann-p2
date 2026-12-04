import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1426
import FiveCheckpoint1428
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1428

def initial : PackedState := FiveCheckpoint1426.packed
def ending : PackedState := FiveCheckpoint1428.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1426 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1426.bin"
def caps1427 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1427.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1426 => caps1426.check s
  | 1427 => caps1427.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1426 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1428
