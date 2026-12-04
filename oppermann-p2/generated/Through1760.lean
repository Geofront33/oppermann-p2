import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1758
import FiveCheckpoint1760
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1760

def initial : PackedState := FiveCheckpoint1758.packed
def ending : PackedState := FiveCheckpoint1760.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1758 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1758.bin"
def caps1759 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1759.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1758 => caps1758.check s
  | 1759 => caps1759.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1758 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1760
