import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1576
import FiveCheckpoint1578
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1578

def initial : PackedState := FiveCheckpoint1576.packed
def ending : PackedState := FiveCheckpoint1578.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1576 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1576.bin"
def caps1577 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1577.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1576 => caps1576.check s
  | 1577 => caps1577.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1576 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1578
