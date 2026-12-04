import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1236
import FiveCheckpoint1238
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1238

def initial : PackedState := FiveCheckpoint1236.packed
def ending : PackedState := FiveCheckpoint1238.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1236 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1236.bin"
def caps1237 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1237.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1236 => caps1236.check s
  | 1237 => caps1237.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1236 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1238
