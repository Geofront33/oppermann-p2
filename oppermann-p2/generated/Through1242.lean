import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1240
import FiveCheckpoint1242
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1242

def initial : PackedState := FiveCheckpoint1240.packed
def ending : PackedState := FiveCheckpoint1242.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1240 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1240.bin"
def caps1241 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1241.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1240 => caps1240.check s
  | 1241 => caps1241.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1240 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1242
