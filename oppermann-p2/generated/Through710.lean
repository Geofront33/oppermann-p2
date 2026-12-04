import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint708
import FiveCheckpoint710
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through710

def initial : PackedState := FiveCheckpoint708.packed
def ending : PackedState := FiveCheckpoint710.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps708 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/708.bin"
def caps709 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/709.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 708 => caps708.check s
  | 709 => caps709.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 708 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through710
