import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1760
import FiveCheckpoint1762
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1762

def initial : PackedState := FiveCheckpoint1760.packed
def ending : PackedState := FiveCheckpoint1762.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1760 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1760.bin"
def caps1761 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1761.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1760 => caps1760.check s
  | 1761 => caps1761.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1760 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1762
