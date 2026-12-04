import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1234
import FiveCheckpoint1236
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1236

def initial : PackedState := FiveCheckpoint1234.packed
def ending : PackedState := FiveCheckpoint1236.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1234 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1234.bin"
def caps1235 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1235.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1234 => caps1234.check s
  | 1235 => caps1235.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1234 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1236
