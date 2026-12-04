import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1010
import FiveCheckpoint1012
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1012

def initial : PackedState := FiveCheckpoint1010.packed
def ending : PackedState := FiveCheckpoint1012.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1010 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1010.bin"
def caps1011 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1011.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1010 => caps1010.check s
  | 1011 => caps1011.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1010 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1012
