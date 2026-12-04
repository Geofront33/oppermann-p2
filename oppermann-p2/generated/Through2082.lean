import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2080
import FiveCheckpoint2082
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2082

def initial : PackedState := FiveCheckpoint2080.packed
def ending : PackedState := FiveCheckpoint2082.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2080 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2080.bin"
def caps2081 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2081.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2080 => caps2080.check s
  | 2081 => caps2081.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2080 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2082
