import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1308
import FiveCheckpoint1310
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1310

def initial : PackedState := FiveCheckpoint1308.packed
def ending : PackedState := FiveCheckpoint1310.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1308 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1308.bin"
def caps1309 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1309.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1308 => caps1308.check s
  | 1309 => caps1309.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1308 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1310
