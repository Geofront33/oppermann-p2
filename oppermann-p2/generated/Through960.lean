import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint958
import FiveCheckpoint960
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through960

def initial : PackedState := FiveCheckpoint958.packed
def ending : PackedState := FiveCheckpoint960.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps958 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/958.bin"
def caps959 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/959.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 958 => caps958.check s
  | 959 => caps959.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 958 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through960
