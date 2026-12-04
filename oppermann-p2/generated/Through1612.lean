import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1610
import FiveCheckpoint1612
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1612

def initial : PackedState := FiveCheckpoint1610.packed
def ending : PackedState := FiveCheckpoint1612.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1610 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1610.bin"
def caps1611 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1611.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1610 => caps1610.check s
  | 1611 => caps1611.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1610 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1612
