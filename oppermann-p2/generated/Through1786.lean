import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1784
import FiveCheckpoint1786
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1786

def initial : PackedState := FiveCheckpoint1784.packed
def ending : PackedState := FiveCheckpoint1786.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1784 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1784.bin"
def caps1785 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1785.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1784 => caps1784.check s
  | 1785 => caps1785.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1784 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1786
