import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2098
import FiveCheckpoint2100
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2100

def initial : PackedState := FiveCheckpoint2098.packed
def ending : PackedState := FiveCheckpoint2100.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2098 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2098.bin"
def caps2099 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2099.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2098 => caps2098.check s
  | 2099 => caps2099.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2098 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2100
