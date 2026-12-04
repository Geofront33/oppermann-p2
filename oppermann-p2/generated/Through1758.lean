import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1756
import FiveCheckpoint1758
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1758

def initial : PackedState := FiveCheckpoint1756.packed
def ending : PackedState := FiveCheckpoint1758.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1756 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1756.bin"
def caps1757 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1757.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1756 => caps1756.check s
  | 1757 => caps1757.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1756 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1758
