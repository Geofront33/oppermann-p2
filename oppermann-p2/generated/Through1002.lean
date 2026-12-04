import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1000
import FiveCheckpoint1002
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1002

def initial : PackedState := FiveCheckpoint1000.packed
def ending : PackedState := FiveCheckpoint1002.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1000 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1000.bin"
def caps1001 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1001.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1000 => caps1000.check s
  | 1001 => caps1001.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1000 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1002
