import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1424
import FiveCheckpoint1426
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1426

def initial : PackedState := FiveCheckpoint1424.packed
def ending : PackedState := FiveCheckpoint1426.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1424 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1424.bin"
def caps1425 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1425.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1424 => caps1424.check s
  | 1425 => caps1425.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1424 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1426
