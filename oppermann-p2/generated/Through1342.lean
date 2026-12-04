import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1340
import FiveCheckpoint1342
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1342

def initial : PackedState := FiveCheckpoint1340.packed
def ending : PackedState := FiveCheckpoint1342.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1340 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1340.bin"
def caps1341 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1341.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1340 => caps1340.check s
  | 1341 => caps1341.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1340 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1342
