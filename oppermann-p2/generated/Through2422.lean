import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2420
import FiveCheckpoint2422
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2422

def initial : PackedState := FiveCheckpoint2420.packed
def ending : PackedState := FiveCheckpoint2422.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2420 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2420.bin"
def caps2421 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2421.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2420 => caps2420.check s
  | 2421 => caps2421.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2420 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2422
