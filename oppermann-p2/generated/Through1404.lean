import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1402
import FiveCheckpoint1404
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1404

def initial : PackedState := FiveCheckpoint1402.packed
def ending : PackedState := FiveCheckpoint1404.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1402 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1402.bin"
def caps1403 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1403.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1402 => caps1402.check s
  | 1403 => caps1403.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1402 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1404
