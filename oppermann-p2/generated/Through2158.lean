import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2156
import FiveCheckpoint2158
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2158

def initial : PackedState := FiveCheckpoint2156.packed
def ending : PackedState := FiveCheckpoint2158.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2156 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2156.bin"
def caps2157 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2157.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2156 => caps2156.check s
  | 2157 => caps2157.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2156 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2158
