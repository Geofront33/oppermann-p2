import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1848
import FiveCheckpoint1850
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1850

def initial : PackedState := FiveCheckpoint1848.packed
def ending : PackedState := FiveCheckpoint1850.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1848 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1848.bin"
def caps1849 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1849.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1848 => caps1848.check s
  | 1849 => caps1849.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1848 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1850
