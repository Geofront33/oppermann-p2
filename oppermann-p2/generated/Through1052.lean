import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1050
import FiveCheckpoint1052
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1052

def initial : PackedState := FiveCheckpoint1050.packed
def ending : PackedState := FiveCheckpoint1052.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1050 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1050.bin"
def caps1051 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1051.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1050 => caps1050.check s
  | 1051 => caps1051.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1050 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1052
