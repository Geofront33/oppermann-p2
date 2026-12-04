import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2026
import FiveCheckpoint2028
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2028

def initial : PackedState := FiveCheckpoint2026.packed
def ending : PackedState := FiveCheckpoint2028.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2026 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2026.bin"
def caps2027 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2027.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2026 => caps2026.check s
  | 2027 => caps2027.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2026 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2028
