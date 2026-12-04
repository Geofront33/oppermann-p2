import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1708
import FiveCheckpoint1710
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1710

def initial : PackedState := FiveCheckpoint1708.packed
def ending : PackedState := FiveCheckpoint1710.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1708 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1708.bin"
def caps1709 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1709.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1708 => caps1708.check s
  | 1709 => caps1709.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1708 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1710
