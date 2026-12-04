import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1998
import FiveCheckpoint2000
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2000

def initial : PackedState := FiveCheckpoint1998.packed
def ending : PackedState := FiveCheckpoint2000.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1998 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1998.bin"
def caps1999 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1999.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1998 => caps1998.check s
  | 1999 => caps1999.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1998 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2000
