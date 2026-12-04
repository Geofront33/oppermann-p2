import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1712
import FiveCheckpoint1714
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1714

def initial : PackedState := FiveCheckpoint1712.packed
def ending : PackedState := FiveCheckpoint1714.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1712 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1712.bin"
def caps1713 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1713.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1712 => caps1712.check s
  | 1713 => caps1713.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1712 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1714
