import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint672
import FiveCheckpoint674
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through674

def initial : PackedState := FiveCheckpoint672.packed
def ending : PackedState := FiveCheckpoint674.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps672 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/672.bin"
def caps673 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/673.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 672 => caps672.check s
  | 673 => caps673.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 672 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through674
