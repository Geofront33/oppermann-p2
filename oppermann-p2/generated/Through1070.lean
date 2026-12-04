import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1068
import FiveCheckpoint1070
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1070

def initial : PackedState := FiveCheckpoint1068.packed
def ending : PackedState := FiveCheckpoint1070.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1068 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1068.bin"
def caps1069 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1069.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1068 => caps1068.check s
  | 1069 => caps1069.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1068 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1070
