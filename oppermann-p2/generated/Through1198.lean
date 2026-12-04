import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1196
import FiveCheckpoint1198
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1198

def initial : PackedState := FiveCheckpoint1196.packed
def ending : PackedState := FiveCheckpoint1198.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1196 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1196.bin"
def caps1197 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1197.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1196 => caps1196.check s
  | 1197 => caps1197.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1196 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1198
