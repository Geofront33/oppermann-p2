import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1354
import FiveCheckpoint1356
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1356

def initial : PackedState := FiveCheckpoint1354.packed
def ending : PackedState := FiveCheckpoint1356.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1354 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1354.bin"
def caps1355 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1355.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1354 => caps1354.check s
  | 1355 => caps1355.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1354 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1356
