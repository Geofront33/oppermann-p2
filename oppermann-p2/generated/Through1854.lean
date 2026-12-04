import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1852
import FiveCheckpoint1854
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1854

def initial : PackedState := FiveCheckpoint1852.packed
def ending : PackedState := FiveCheckpoint1854.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1852 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1852.bin"
def caps1853 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1853.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1852 => caps1852.check s
  | 1853 => caps1853.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1852 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1854
