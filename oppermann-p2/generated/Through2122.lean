import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2120
import FiveCheckpoint2122
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2122

def initial : PackedState := FiveCheckpoint2120.packed
def ending : PackedState := FiveCheckpoint2122.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2120 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2120.bin"
def caps2121 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2121.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2120 => caps2120.check s
  | 2121 => caps2121.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2120 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2122
