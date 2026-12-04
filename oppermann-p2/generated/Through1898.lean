import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1896
import FiveCheckpoint1898
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1898

def initial : PackedState := FiveCheckpoint1896.packed
def ending : PackedState := FiveCheckpoint1898.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1896 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1896.bin"
def caps1897 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1897.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1896 => caps1896.check s
  | 1897 => caps1897.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1896 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1898
