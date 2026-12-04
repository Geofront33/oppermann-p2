import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2144
import FiveCheckpoint2146
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2146

def initial : PackedState := FiveCheckpoint2144.packed
def ending : PackedState := FiveCheckpoint2146.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2144 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2144.bin"
def caps2145 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2145.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2144 => caps2144.check s
  | 2145 => caps2145.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2144 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2146
