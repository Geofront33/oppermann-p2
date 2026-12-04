import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1858
import FiveCheckpoint1860
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1860

def initial : PackedState := FiveCheckpoint1858.packed
def ending : PackedState := FiveCheckpoint1860.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1858 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1858.bin"
def caps1859 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1859.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1858 => caps1858.check s
  | 1859 => caps1859.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1858 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1860
