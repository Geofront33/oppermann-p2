import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2208
import FiveCheckpoint2210
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2210

def initial : PackedState := FiveCheckpoint2208.packed
def ending : PackedState := FiveCheckpoint2210.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2208 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2208.bin"
def caps2209 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2209.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2208 => caps2208.check s
  | 2209 => caps2209.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2208 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2210
