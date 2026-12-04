import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1826
import FiveCheckpoint1828
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1828

def initial : PackedState := FiveCheckpoint1826.packed
def ending : PackedState := FiveCheckpoint1828.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1826 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1826.bin"
def caps1827 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1827.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1826 => caps1826.check s
  | 1827 => caps1827.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1826 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1828
