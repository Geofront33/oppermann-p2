import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1636
import FiveCheckpoint1638
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1638

def initial : PackedState := FiveCheckpoint1636.packed
def ending : PackedState := FiveCheckpoint1638.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1636 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1636.bin"
def caps1637 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1637.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1636 => caps1636.check s
  | 1637 => caps1637.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1636 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1638
