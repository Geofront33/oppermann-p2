import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1448
import FiveCheckpoint1450
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1450

def initial : PackedState := FiveCheckpoint1448.packed
def ending : PackedState := FiveCheckpoint1450.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1448 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1448.bin"
def caps1449 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1449.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1448 => caps1448.check s
  | 1449 => caps1449.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1448 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1450
