import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint712
import FiveCheckpoint714
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through714

def initial : PackedState := FiveCheckpoint712.packed
def ending : PackedState := FiveCheckpoint714.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps712 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/712.bin"
def caps713 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/713.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 712 => caps712.check s
  | 713 => caps713.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 712 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through714
