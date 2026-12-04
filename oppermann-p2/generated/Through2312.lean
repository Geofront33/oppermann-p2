import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2310
import FiveCheckpoint2312
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2312

def initial : PackedState := FiveCheckpoint2310.packed
def ending : PackedState := FiveCheckpoint2312.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2310 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2310.bin"
def caps2311 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2311.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2310 => caps2310.check s
  | 2311 => caps2311.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2310 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2312
