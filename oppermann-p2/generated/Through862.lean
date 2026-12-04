import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint860
import FiveCheckpoint862
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through862

def initial : PackedState := FiveCheckpoint860.packed
def ending : PackedState := FiveCheckpoint862.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps860 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/860.bin"
def caps861 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/861.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 860 => caps860.check s
  | 861 => caps861.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 860 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through862
