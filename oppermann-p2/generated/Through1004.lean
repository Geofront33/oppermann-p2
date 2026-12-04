import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1002
import FiveCheckpoint1004
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1004

def initial : PackedState := FiveCheckpoint1002.packed
def ending : PackedState := FiveCheckpoint1004.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1002 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1002.bin"
def caps1003 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1003.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1002 => caps1002.check s
  | 1003 => caps1003.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1002 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1004
