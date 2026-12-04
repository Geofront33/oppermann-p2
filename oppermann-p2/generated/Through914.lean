import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint912
import FiveCheckpoint914
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through914

def initial : PackedState := FiveCheckpoint912.packed
def ending : PackedState := FiveCheckpoint914.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps912 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/912.bin"
def caps913 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/913.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 912 => caps912.check s
  | 913 => caps913.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 912 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through914
