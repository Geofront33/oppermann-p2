import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1040
import FiveCheckpoint1042
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1042

def initial : PackedState := FiveCheckpoint1040.packed
def ending : PackedState := FiveCheckpoint1042.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1040 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1040.bin"
def caps1041 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1041.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1040 => caps1040.check s
  | 1041 => caps1041.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1040 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1042
