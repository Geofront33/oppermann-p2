import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1652
import FiveCheckpoint1654
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1654

def initial : PackedState := FiveCheckpoint1652.packed
def ending : PackedState := FiveCheckpoint1654.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1652 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1652.bin"
def caps1653 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1653.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1652 => caps1652.check s
  | 1653 => caps1653.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1652 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1654
