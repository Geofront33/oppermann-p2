import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1778
import FiveCheckpoint1780
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1780

def initial : PackedState := FiveCheckpoint1778.packed
def ending : PackedState := FiveCheckpoint1780.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1778 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1778.bin"
def caps1779 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1779.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1778 => caps1778.check s
  | 1779 => caps1779.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1778 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1780
