import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1450
import FiveCheckpoint1452
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1452

def initial : PackedState := FiveCheckpoint1450.packed
def ending : PackedState := FiveCheckpoint1452.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1450 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1450.bin"
def caps1451 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1451.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1450 => caps1450.check s
  | 1451 => caps1451.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1450 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1452
