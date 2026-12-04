import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2060
import FiveCheckpoint2062
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2062

def initial : PackedState := FiveCheckpoint2060.packed
def ending : PackedState := FiveCheckpoint2062.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2060 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2060.bin"
def caps2061 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2061.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2060 => caps2060.check s
  | 2061 => caps2061.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2060 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2062
