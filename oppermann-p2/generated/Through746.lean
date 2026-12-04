import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint744
import FiveCheckpoint746
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through746

def initial : PackedState := FiveCheckpoint744.packed
def ending : PackedState := FiveCheckpoint746.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps744 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/744.bin"
def caps745 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/745.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 744 => caps744.check s
  | 745 => caps745.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 744 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through746
