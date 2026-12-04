import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1684
import FiveCheckpoint1686
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1686

def initial : PackedState := FiveCheckpoint1684.packed
def ending : PackedState := FiveCheckpoint1686.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1684 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1684.bin"
def caps1685 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1685.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1684 => caps1684.check s
  | 1685 => caps1685.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1684 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1686
