import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2322
import FiveCheckpoint2324
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2324

def initial : PackedState := FiveCheckpoint2322.packed
def ending : PackedState := FiveCheckpoint2324.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2322 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2322.bin"
def caps2323 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2323.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2322 => caps2322.check s
  | 2323 => caps2323.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2322 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2324
