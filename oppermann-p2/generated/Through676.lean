import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint674
import FiveCheckpoint676
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through676

def initial : PackedState := FiveCheckpoint674.packed
def ending : PackedState := FiveCheckpoint676.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps674 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/674.bin"
def caps675 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/675.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 674 => caps674.check s
  | 675 => caps675.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 674 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through676
