import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1990
import FiveCheckpoint1992
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1992

def initial : PackedState := FiveCheckpoint1990.packed
def ending : PackedState := FiveCheckpoint1992.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1990 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1990.bin"
def caps1991 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1991.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1990 => caps1990.check s
  | 1991 => caps1991.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1990 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1992
