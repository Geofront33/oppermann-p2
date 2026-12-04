import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1668
import FiveCheckpoint1670
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1670

def initial : PackedState := FiveCheckpoint1668.packed
def ending : PackedState := FiveCheckpoint1670.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1668 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1668.bin"
def caps1669 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1669.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1668 => caps1668.check s
  | 1669 => caps1669.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1668 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1670
