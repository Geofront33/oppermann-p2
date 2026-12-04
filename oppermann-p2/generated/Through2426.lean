import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2424
import FiveCheckpoint2426
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2426

def initial : PackedState := FiveCheckpoint2424.packed
def ending : PackedState := FiveCheckpoint2426.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2424 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2424.bin"
def caps2425 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2425.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2424 => caps2424.check s
  | 2425 => caps2425.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2424 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2426
