import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1658
import FiveCheckpoint1660
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1660

def initial : PackedState := FiveCheckpoint1658.packed
def ending : PackedState := FiveCheckpoint1660.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1658 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1658.bin"
def caps1659 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1659.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1658 => caps1658.check s
  | 1659 => caps1659.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1658 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1660
