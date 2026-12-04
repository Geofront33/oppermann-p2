import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint956
import FiveCheckpoint958
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through958

def initial : PackedState := FiveCheckpoint956.packed
def ending : PackedState := FiveCheckpoint958.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps956 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/956.bin"
def caps957 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/957.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 956 => caps956.check s
  | 957 => caps957.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 956 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through958
