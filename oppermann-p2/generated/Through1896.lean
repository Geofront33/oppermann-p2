import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1894
import FiveCheckpoint1896
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1896

def initial : PackedState := FiveCheckpoint1894.packed
def ending : PackedState := FiveCheckpoint1896.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1894 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1894.bin"
def caps1895 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1895.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1894 => caps1894.check s
  | 1895 => caps1895.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1894 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1896
