import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1606
import FiveCheckpoint1608
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1608

def initial : PackedState := FiveCheckpoint1606.packed
def ending : PackedState := FiveCheckpoint1608.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1606 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1606.bin"
def caps1607 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1607.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1606 => caps1606.check s
  | 1607 => caps1607.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1606 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1608
