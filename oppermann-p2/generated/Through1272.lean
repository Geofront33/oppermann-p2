import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1270
import FiveCheckpoint1272
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1272

def initial : PackedState := FiveCheckpoint1270.packed
def ending : PackedState := FiveCheckpoint1272.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1270 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1270.bin"
def caps1271 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1271.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1270 => caps1270.check s
  | 1271 => caps1271.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1270 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1272
