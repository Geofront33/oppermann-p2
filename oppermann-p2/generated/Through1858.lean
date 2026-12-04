import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1856
import FiveCheckpoint1858
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1858

def initial : PackedState := FiveCheckpoint1856.packed
def ending : PackedState := FiveCheckpoint1858.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1856 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1856.bin"
def caps1857 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1857.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1856 => caps1856.check s
  | 1857 => caps1857.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1856 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1858
