import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint682
import FiveCheckpoint684
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through684

def initial : PackedState := FiveCheckpoint682.packed
def ending : PackedState := FiveCheckpoint684.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps682 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/682.bin"
def caps683 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/683.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 682 => caps682.check s
  | 683 => caps683.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 682 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through684
