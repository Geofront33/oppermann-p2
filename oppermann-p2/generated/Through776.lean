import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint774
import FiveCheckpoint776
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through776

def initial : PackedState := FiveCheckpoint774.packed
def ending : PackedState := FiveCheckpoint776.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps774 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/774.bin"
def caps775 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/775.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 774 => caps774.check s
  | 775 => caps775.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 774 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through776
