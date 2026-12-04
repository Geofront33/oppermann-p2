import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint988
import FiveCheckpoint990
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through990

def initial : PackedState := FiveCheckpoint988.packed
def ending : PackedState := FiveCheckpoint990.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps988 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/988.bin"
def caps989 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/989.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 988 => caps988.check s
  | 989 => caps989.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 988 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through990
