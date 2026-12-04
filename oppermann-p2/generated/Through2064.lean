import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2062
import FiveCheckpoint2064
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2064

def initial : PackedState := FiveCheckpoint2062.packed
def ending : PackedState := FiveCheckpoint2064.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2062 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2062.bin"
def caps2063 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2063.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2062 => caps2062.check s
  | 2063 => caps2063.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2062 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2064
