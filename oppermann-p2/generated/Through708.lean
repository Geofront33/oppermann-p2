import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint706
import FiveCheckpoint708
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through708

def initial : PackedState := FiveCheckpoint706.packed
def ending : PackedState := FiveCheckpoint708.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps706 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/706.bin"
def caps707 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/707.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 706 => caps706.check s
  | 707 => caps707.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 706 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through708
