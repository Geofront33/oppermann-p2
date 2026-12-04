import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1696
import FiveCheckpoint1698
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1698

def initial : PackedState := FiveCheckpoint1696.packed
def ending : PackedState := FiveCheckpoint1698.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1696 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1696.bin"
def caps1697 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1697.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1696 => caps1696.check s
  | 1697 => caps1697.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1696 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1698
