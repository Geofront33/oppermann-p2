import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint824
import FiveCheckpoint826
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through826

def initial : PackedState := FiveCheckpoint824.packed
def ending : PackedState := FiveCheckpoint826.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps824 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/824.bin"
def caps825 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/825.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 824 => caps824.check s
  | 825 => caps825.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 824 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through826
