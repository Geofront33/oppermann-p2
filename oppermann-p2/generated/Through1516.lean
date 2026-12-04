import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1514
import FiveCheckpoint1516
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1516

def initial : PackedState := FiveCheckpoint1514.packed
def ending : PackedState := FiveCheckpoint1516.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1514 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1514.bin"
def caps1515 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1515.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1514 => caps1514.check s
  | 1515 => caps1515.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1514 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1516
