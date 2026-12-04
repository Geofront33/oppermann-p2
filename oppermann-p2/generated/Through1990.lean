import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1988
import FiveCheckpoint1990
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1990

def initial : PackedState := FiveCheckpoint1988.packed
def ending : PackedState := FiveCheckpoint1990.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1988 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1988.bin"
def caps1989 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1989.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1988 => caps1988.check s
  | 1989 => caps1989.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1988 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1990
