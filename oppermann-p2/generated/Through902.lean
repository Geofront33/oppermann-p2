import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint900
import FiveCheckpoint902
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through902

def initial : PackedState := FiveCheckpoint900.packed
def ending : PackedState := FiveCheckpoint902.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps900 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/900.bin"
def caps901 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/901.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 900 => caps900.check s
  | 901 => caps901.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 900 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through902
