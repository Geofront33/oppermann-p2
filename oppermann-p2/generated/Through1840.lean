import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1838
import FiveCheckpoint1840
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1840

def initial : PackedState := FiveCheckpoint1838.packed
def ending : PackedState := FiveCheckpoint1840.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1838 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1838.bin"
def caps1839 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1839.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1838 => caps1838.check s
  | 1839 => caps1839.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1838 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1840
