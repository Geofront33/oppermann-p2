import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1840
import FiveCheckpoint1842
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1842

def initial : PackedState := FiveCheckpoint1840.packed
def ending : PackedState := FiveCheckpoint1842.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1840 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1840.bin"
def caps1841 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1841.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1840 => caps1840.check s
  | 1841 => caps1841.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1840 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1842
