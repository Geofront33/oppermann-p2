import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint722
import FiveCheckpoint724
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through724

def initial : PackedState := FiveCheckpoint722.packed
def ending : PackedState := FiveCheckpoint724.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps722 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/722.bin"
def caps723 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/723.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 722 => caps722.check s
  | 723 => caps723.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 722 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through724
