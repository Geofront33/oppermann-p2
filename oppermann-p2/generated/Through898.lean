import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint896
import FiveCheckpoint898
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through898

def initial : PackedState := FiveCheckpoint896.packed
def ending : PackedState := FiveCheckpoint898.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps896 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/896.bin"
def caps897 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/897.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 896 => caps896.check s
  | 897 => caps897.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 896 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through898
