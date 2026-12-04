import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1630
import FiveCheckpoint1632
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1632

def initial : PackedState := FiveCheckpoint1630.packed
def ending : PackedState := FiveCheckpoint1632.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1630 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1630.bin"
def caps1631 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1631.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1630 => caps1630.check s
  | 1631 => caps1631.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1630 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1632
