import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1516
import FiveCheckpoint1518
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1518

def initial : PackedState := FiveCheckpoint1516.packed
def ending : PackedState := FiveCheckpoint1518.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1516 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1516.bin"
def caps1517 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1517.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1516 => caps1516.check s
  | 1517 => caps1517.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1516 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1518
