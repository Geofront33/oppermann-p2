import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint980
import FiveCheckpoint982
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through982

def initial : PackedState := FiveCheckpoint980.packed
def ending : PackedState := FiveCheckpoint982.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps980 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/980.bin"
def caps981 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/981.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 980 => caps980.check s
  | 981 => caps981.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 980 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through982
