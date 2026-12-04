import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1744
import FiveCheckpoint1746
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1746

def initial : PackedState := FiveCheckpoint1744.packed
def ending : PackedState := FiveCheckpoint1746.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1744 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1744.bin"
def caps1745 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1745.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1744 => caps1744.check s
  | 1745 => caps1745.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1744 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1746
