import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint834
import FiveCheckpoint836
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through836

def initial : PackedState := FiveCheckpoint834.packed
def ending : PackedState := FiveCheckpoint836.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps834 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/834.bin"
def caps835 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/835.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 834 => caps834.check s
  | 835 => caps835.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 834 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through836
