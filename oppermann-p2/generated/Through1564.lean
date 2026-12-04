import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1562
import FiveCheckpoint1564
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1564

def initial : PackedState := FiveCheckpoint1562.packed
def ending : PackedState := FiveCheckpoint1564.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1562 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1562.bin"
def caps1563 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1563.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1562 => caps1562.check s
  | 1563 => caps1563.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1562 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1564
