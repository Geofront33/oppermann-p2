import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1632
import FiveCheckpoint1634
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1634

def initial : PackedState := FiveCheckpoint1632.packed
def ending : PackedState := FiveCheckpoint1634.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1632 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1632.bin"
def caps1633 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1633.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1632 => caps1632.check s
  | 1633 => caps1633.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1632 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1634
