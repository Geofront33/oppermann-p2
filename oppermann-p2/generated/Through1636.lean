import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1634
import FiveCheckpoint1636
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1636

def initial : PackedState := FiveCheckpoint1634.packed
def ending : PackedState := FiveCheckpoint1636.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1634 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1634.bin"
def caps1635 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1635.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1634 => caps1634.check s
  | 1635 => caps1635.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1634 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1636
