import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint924
import FiveCheckpoint926
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through926

def initial : PackedState := FiveCheckpoint924.packed
def ending : PackedState := FiveCheckpoint926.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps924 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/924.bin"
def caps925 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/925.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 924 => caps924.check s
  | 925 => caps925.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 924 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through926
