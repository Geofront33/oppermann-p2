import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1880
import FiveCheckpoint1882
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1882

def initial : PackedState := FiveCheckpoint1880.packed
def ending : PackedState := FiveCheckpoint1882.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1880 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1880.bin"
def caps1881 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1881.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1880 => caps1880.check s
  | 1881 => caps1881.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1880 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1882
