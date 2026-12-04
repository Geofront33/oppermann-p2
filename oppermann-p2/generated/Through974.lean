import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint972
import FiveCheckpoint974
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through974

def initial : PackedState := FiveCheckpoint972.packed
def ending : PackedState := FiveCheckpoint974.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps972 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/972.bin"
def caps973 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/973.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 972 => caps972.check s
  | 973 => caps973.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 972 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through974
