import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1824
import FiveCheckpoint1826
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1826

def initial : PackedState := FiveCheckpoint1824.packed
def ending : PackedState := FiveCheckpoint1826.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1824 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1824.bin"
def caps1825 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1825.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1824 => caps1824.check s
  | 1825 => caps1825.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1824 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1826
