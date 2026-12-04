import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1410
import FiveCheckpoint1412
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1412

def initial : PackedState := FiveCheckpoint1410.packed
def ending : PackedState := FiveCheckpoint1412.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1410 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1410.bin"
def caps1411 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1411.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1410 => caps1410.check s
  | 1411 => caps1411.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1410 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1412
