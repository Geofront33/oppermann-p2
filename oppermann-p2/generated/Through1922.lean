import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1920
import FiveCheckpoint1922
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1922

def initial : PackedState := FiveCheckpoint1920.packed
def ending : PackedState := FiveCheckpoint1922.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1920 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1920.bin"
def caps1921 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1921.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1920 => caps1920.check s
  | 1921 => caps1921.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1920 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1922
