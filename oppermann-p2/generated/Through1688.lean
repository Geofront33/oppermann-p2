import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1686
import FiveCheckpoint1688
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1688

def initial : PackedState := FiveCheckpoint1686.packed
def ending : PackedState := FiveCheckpoint1688.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1686 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1686.bin"
def caps1687 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1687.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1686 => caps1686.check s
  | 1687 => caps1687.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1686 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1688
