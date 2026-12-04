import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint868
import FiveCheckpoint870
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through870

def initial : PackedState := FiveCheckpoint868.packed
def ending : PackedState := FiveCheckpoint870.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps868 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/868.bin"
def caps869 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/869.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 868 => caps868.check s
  | 869 => caps869.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 868 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through870
