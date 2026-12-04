import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint904
import FiveCheckpoint906
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through906

def initial : PackedState := FiveCheckpoint904.packed
def ending : PackedState := FiveCheckpoint906.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps904 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/904.bin"
def caps905 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/905.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 904 => caps904.check s
  | 905 => caps905.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 904 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through906
