import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint826
import FiveCheckpoint828
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through828

def initial : PackedState := FiveCheckpoint826.packed
def ending : PackedState := FiveCheckpoint828.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps826 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/826.bin"
def caps827 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/827.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 826 => caps826.check s
  | 827 => caps827.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 826 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through828
