import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint872
import FiveCheckpoint874
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through874

def initial : PackedState := FiveCheckpoint872.packed
def ending : PackedState := FiveCheckpoint874.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps872 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/872.bin"
def caps873 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/873.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 872 => caps872.check s
  | 873 => caps873.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 872 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through874
