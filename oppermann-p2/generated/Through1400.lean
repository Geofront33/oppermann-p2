import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1398
import FiveCheckpoint1400
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1400

def initial : PackedState := FiveCheckpoint1398.packed
def ending : PackedState := FiveCheckpoint1400.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1398 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1398.bin"
def caps1399 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1399.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1398 => caps1398.check s
  | 1399 => caps1399.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1398 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1400
