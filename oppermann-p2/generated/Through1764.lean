import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1762
import FiveCheckpoint1764
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1764

def initial : PackedState := FiveCheckpoint1762.packed
def ending : PackedState := FiveCheckpoint1764.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1762 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1762.bin"
def caps1763 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1763.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1762 => caps1762.check s
  | 1763 => caps1763.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1762 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1764
