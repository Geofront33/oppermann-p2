import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1008
import FiveCheckpoint1010
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1010

def initial : PackedState := FiveCheckpoint1008.packed
def ending : PackedState := FiveCheckpoint1010.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1008 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1008.bin"
def caps1009 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1009.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1008 => caps1008.check s
  | 1009 => caps1009.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1008 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1010
