import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint792
import FiveCheckpoint794
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through794

def initial : PackedState := FiveCheckpoint792.packed
def ending : PackedState := FiveCheckpoint794.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps792 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/792.bin"
def caps793 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/793.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 792 => caps792.check s
  | 793 => caps793.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 792 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through794
