import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1792
import FiveCheckpoint1794
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1794

def initial : PackedState := FiveCheckpoint1792.packed
def ending : PackedState := FiveCheckpoint1794.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1792 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1792.bin"
def caps1793 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1793.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1792 => caps1792.check s
  | 1793 => caps1793.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1792 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1794
