import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint784
import FiveCheckpoint786
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through786

def initial : PackedState := FiveCheckpoint784.packed
def ending : PackedState := FiveCheckpoint786.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps784 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/784.bin"
def caps785 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/785.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 784 => caps784.check s
  | 785 => caps785.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 784 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through786
