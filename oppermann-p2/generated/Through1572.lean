import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1570
import FiveCheckpoint1572
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1572

def initial : PackedState := FiveCheckpoint1570.packed
def ending : PackedState := FiveCheckpoint1572.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1570 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1570.bin"
def caps1571 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1571.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1570 => caps1570.check s
  | 1571 => caps1571.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1570 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1572
