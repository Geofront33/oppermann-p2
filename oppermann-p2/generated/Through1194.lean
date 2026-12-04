import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1192
import FiveCheckpoint1194
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1194

def initial : PackedState := FiveCheckpoint1192.packed
def ending : PackedState := FiveCheckpoint1194.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1192 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1192.bin"
def caps1193 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1193.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1192 => caps1192.check s
  | 1193 => caps1193.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1192 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1194
