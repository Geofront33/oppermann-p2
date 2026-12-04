import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint822
import FiveCheckpoint824
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through824

def initial : PackedState := FiveCheckpoint822.packed
def ending : PackedState := FiveCheckpoint824.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps822 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/822.bin"
def caps823 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/823.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 822 => caps822.check s
  | 823 => caps823.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 822 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through824
