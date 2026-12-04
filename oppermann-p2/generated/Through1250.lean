import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1248
import FiveCheckpoint1250
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1250

def initial : PackedState := FiveCheckpoint1248.packed
def ending : PackedState := FiveCheckpoint1250.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1248 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1248.bin"
def caps1249 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1249.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1248 => caps1248.check s
  | 1249 => caps1249.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1248 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1250
