import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint704
import FiveCheckpoint706
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through706

def initial : PackedState := FiveCheckpoint704.packed
def ending : PackedState := FiveCheckpoint706.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps704 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/704.bin"
def caps705 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/705.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 704 => caps704.check s
  | 705 => caps705.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 704 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through706
