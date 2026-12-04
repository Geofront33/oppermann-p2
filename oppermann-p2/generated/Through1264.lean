import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1262
import FiveCheckpoint1264
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1264

def initial : PackedState := FiveCheckpoint1262.packed
def ending : PackedState := FiveCheckpoint1264.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1262 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1262.bin"
def caps1263 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1263.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1262 => caps1262.check s
  | 1263 => caps1263.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1262 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1264
