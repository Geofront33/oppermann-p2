import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2146
import FiveCheckpoint2148
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2148

def initial : PackedState := FiveCheckpoint2146.packed
def ending : PackedState := FiveCheckpoint2148.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2146 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2146.bin"
def caps2147 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2147.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2146 => caps2146.check s
  | 2147 => caps2147.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2146 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2148
