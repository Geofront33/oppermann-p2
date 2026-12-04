import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint916
import FiveCheckpoint918
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through918

def initial : PackedState := FiveCheckpoint916.packed
def ending : PackedState := FiveCheckpoint918.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps916 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/916.bin"
def caps917 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/917.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 916 => caps916.check s
  | 917 => caps917.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 916 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through918
