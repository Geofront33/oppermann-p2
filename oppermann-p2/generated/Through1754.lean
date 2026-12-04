import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1752
import FiveCheckpoint1754
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1754

def initial : PackedState := FiveCheckpoint1752.packed
def ending : PackedState := FiveCheckpoint1754.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1752 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1752.bin"
def caps1753 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1753.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1752 => caps1752.check s
  | 1753 => caps1753.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1752 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1754
