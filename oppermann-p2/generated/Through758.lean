import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint756
import FiveCheckpoint758
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through758

def initial : PackedState := FiveCheckpoint756.packed
def ending : PackedState := FiveCheckpoint758.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps756 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/756.bin"
def caps757 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/757.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 756 => caps756.check s
  | 757 => caps757.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 756 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through758
