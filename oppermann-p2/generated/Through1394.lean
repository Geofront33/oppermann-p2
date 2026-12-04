import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1392
import FiveCheckpoint1394
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1394

def initial : PackedState := FiveCheckpoint1392.packed
def ending : PackedState := FiveCheckpoint1394.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1392 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1392.bin"
def caps1393 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1393.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1392 => caps1392.check s
  | 1393 => caps1393.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1392 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1394
