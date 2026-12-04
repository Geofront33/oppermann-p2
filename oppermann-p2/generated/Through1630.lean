import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1628
import FiveCheckpoint1630
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1630

def initial : PackedState := FiveCheckpoint1628.packed
def ending : PackedState := FiveCheckpoint1630.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1628 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1628.bin"
def caps1629 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1629.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1628 => caps1628.check s
  | 1629 => caps1629.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1628 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1630
