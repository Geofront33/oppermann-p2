import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1850
import FiveCheckpoint1852
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1852

def initial : PackedState := FiveCheckpoint1850.packed
def ending : PackedState := FiveCheckpoint1852.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1850 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1850.bin"
def caps1851 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1851.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1850 => caps1850.check s
  | 1851 => caps1851.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1850 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1852
