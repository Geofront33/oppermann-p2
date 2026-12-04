import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint758
import FiveCheckpoint760
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through760

def initial : PackedState := FiveCheckpoint758.packed
def ending : PackedState := FiveCheckpoint760.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps758 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/758.bin"
def caps759 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/759.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 758 => caps758.check s
  | 759 => caps759.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 758 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through760
