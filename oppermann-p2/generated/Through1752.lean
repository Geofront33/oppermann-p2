import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1750
import FiveCheckpoint1752
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1752

def initial : PackedState := FiveCheckpoint1750.packed
def ending : PackedState := FiveCheckpoint1752.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1750 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1750.bin"
def caps1751 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1751.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1750 => caps1750.check s
  | 1751 => caps1751.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1750 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1752
