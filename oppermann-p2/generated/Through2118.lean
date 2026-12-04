import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2116
import FiveCheckpoint2118
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2118

def initial : PackedState := FiveCheckpoint2116.packed
def ending : PackedState := FiveCheckpoint2118.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2116 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2116.bin"
def caps2117 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2117.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2116 => caps2116.check s
  | 2117 => caps2117.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2116 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2118
