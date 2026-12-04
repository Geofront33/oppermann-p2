import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint886
import FiveCheckpoint888
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through888

def initial : PackedState := FiveCheckpoint886.packed
def ending : PackedState := FiveCheckpoint888.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps886 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/886.bin"
def caps887 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/887.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 886 => caps886.check s
  | 887 => caps887.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 886 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through888
