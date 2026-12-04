import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2082
import FiveCheckpoint2084
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2084

def initial : PackedState := FiveCheckpoint2082.packed
def ending : PackedState := FiveCheckpoint2084.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2082 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2082.bin"
def caps2083 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2083.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2082 => caps2082.check s
  | 2083 => caps2083.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2082 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2084
