import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1918
import FiveCheckpoint1920
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1920

def initial : PackedState := FiveCheckpoint1918.packed
def ending : PackedState := FiveCheckpoint1920.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1918 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1918.bin"
def caps1919 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1919.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1918 => caps1918.check s
  | 1919 => caps1919.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1918 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1920
