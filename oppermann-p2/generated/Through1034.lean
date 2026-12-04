import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1032
import FiveCheckpoint1034
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1034

def initial : PackedState := FiveCheckpoint1032.packed
def ending : PackedState := FiveCheckpoint1034.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1032 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1032.bin"
def caps1033 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1033.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1032 => caps1032.check s
  | 1033 => caps1033.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1032 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1034
