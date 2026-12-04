import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1822
import FiveCheckpoint1824
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1824

def initial : PackedState := FiveCheckpoint1822.packed
def ending : PackedState := FiveCheckpoint1824.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1822 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1822.bin"
def caps1823 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1823.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1822 => caps1822.check s
  | 1823 => caps1823.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1822 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1824
