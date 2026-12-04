import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1016
import FiveCheckpoint1018
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1018

def initial : PackedState := FiveCheckpoint1016.packed
def ending : PackedState := FiveCheckpoint1018.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1016 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1016.bin"
def caps1017 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1017.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1016 => caps1016.check s
  | 1017 => caps1017.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1016 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1018
