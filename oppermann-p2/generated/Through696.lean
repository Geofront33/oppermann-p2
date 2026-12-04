import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint694
import FiveCheckpoint696
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through696

def initial : PackedState := FiveCheckpoint694.packed
def ending : PackedState := FiveCheckpoint696.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps694 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/694.bin"
def caps695 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/695.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 694 => caps694.check s
  | 695 => caps695.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 694 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through696
