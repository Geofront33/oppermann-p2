import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint968
import FiveCheckpoint970
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through970

def initial : PackedState := FiveCheckpoint968.packed
def ending : PackedState := FiveCheckpoint970.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps968 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/968.bin"
def caps969 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/969.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 968 => caps968.check s
  | 969 => caps969.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 968 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through970
