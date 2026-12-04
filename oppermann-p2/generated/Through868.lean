import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint866
import FiveCheckpoint868
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through868

def initial : PackedState := FiveCheckpoint866.packed
def ending : PackedState := FiveCheckpoint868.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps866 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/866.bin"
def caps867 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/867.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 866 => caps866.check s
  | 867 => caps867.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 866 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through868
