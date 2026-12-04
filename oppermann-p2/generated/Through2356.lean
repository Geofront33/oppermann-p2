import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2354
import FiveCheckpoint2356
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2356

def initial : PackedState := FiveCheckpoint2354.packed
def ending : PackedState := FiveCheckpoint2356.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2354 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2354.bin"
def caps2355 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2355.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2354 => caps2354.check s
  | 2355 => caps2355.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2354 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2356
