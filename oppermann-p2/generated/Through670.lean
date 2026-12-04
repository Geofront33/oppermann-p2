import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint668
import FiveCheckpoint670
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through670

def initial : PackedState := FiveCheckpoint668.packed
def ending : PackedState := FiveCheckpoint670.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps668 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/668.bin"
def caps669 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/669.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 668 => caps668.check s
  | 669 => caps669.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 668 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through670
