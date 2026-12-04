import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1916
import FiveCheckpoint1918
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1918

def initial : PackedState := FiveCheckpoint1916.packed
def ending : PackedState := FiveCheckpoint1918.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1916 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1916.bin"
def caps1917 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1917.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1916 => caps1916.check s
  | 1917 => caps1917.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1916 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1918
