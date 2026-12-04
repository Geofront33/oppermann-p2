import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint726
import FiveCheckpoint728
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through728

def initial : PackedState := FiveCheckpoint726.packed
def ending : PackedState := FiveCheckpoint728.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps726 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/726.bin"
def caps727 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/727.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 726 => caps726.check s
  | 727 => caps727.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 726 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through728
