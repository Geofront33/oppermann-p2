import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint778
import FiveCheckpoint780
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through780

def initial : PackedState := FiveCheckpoint778.packed
def ending : PackedState := FiveCheckpoint780.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps778 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/778.bin"
def caps779 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/779.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 778 => caps778.check s
  | 779 => caps779.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 778 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through780
