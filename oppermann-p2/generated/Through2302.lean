import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2300
import FiveCheckpoint2302
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2302

def initial : PackedState := FiveCheckpoint2300.packed
def ending : PackedState := FiveCheckpoint2302.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2300 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2300.bin"
def caps2301 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2301.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2300 => caps2300.check s
  | 2301 => caps2301.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2300 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2302
