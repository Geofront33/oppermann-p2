import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1400
import FiveCheckpoint1402
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1402

def initial : PackedState := FiveCheckpoint1400.packed
def ending : PackedState := FiveCheckpoint1402.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1400 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1400.bin"
def caps1401 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1401.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1400 => caps1400.check s
  | 1401 => caps1401.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1400 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1402
