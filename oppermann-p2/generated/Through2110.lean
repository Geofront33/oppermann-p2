import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2108
import FiveCheckpoint2110
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2110

def initial : PackedState := FiveCheckpoint2108.packed
def ending : PackedState := FiveCheckpoint2110.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2108 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2108.bin"
def caps2109 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2109.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2108 => caps2108.check s
  | 2109 => caps2109.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2108 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2110
