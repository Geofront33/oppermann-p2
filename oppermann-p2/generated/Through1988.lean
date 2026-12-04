import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1986
import FiveCheckpoint1988
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1988

def initial : PackedState := FiveCheckpoint1986.packed
def ending : PackedState := FiveCheckpoint1988.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1986 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1986.bin"
def caps1987 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1987.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1986 => caps1986.check s
  | 1987 => caps1987.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1986 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1988
