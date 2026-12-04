import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1724
import FiveCheckpoint1726
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1726

def initial : PackedState := FiveCheckpoint1724.packed
def ending : PackedState := FiveCheckpoint1726.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1724 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1724.bin"
def caps1725 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1725.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1724 => caps1724.check s
  | 1725 => caps1725.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1724 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1726
