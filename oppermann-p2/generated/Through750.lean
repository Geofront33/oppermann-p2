import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint748
import FiveCheckpoint750
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through750

def initial : PackedState := FiveCheckpoint748.packed
def ending : PackedState := FiveCheckpoint750.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps748 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/748.bin"
def caps749 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/749.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 748 => caps748.check s
  | 749 => caps749.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 748 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through750
