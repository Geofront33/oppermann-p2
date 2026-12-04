import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint844
import FiveCheckpoint846
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through846

def initial : PackedState := FiveCheckpoint844.packed
def ending : PackedState := FiveCheckpoint846.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps844 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/844.bin"
def caps845 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/845.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 844 => caps844.check s
  | 845 => caps845.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 844 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through846
