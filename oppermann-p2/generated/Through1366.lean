import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1364
import FiveCheckpoint1366
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1366

def initial : PackedState := FiveCheckpoint1364.packed
def ending : PackedState := FiveCheckpoint1366.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1364 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1364.bin"
def caps1365 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1365.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1364 => caps1364.check s
  | 1365 => caps1365.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1364 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1366
