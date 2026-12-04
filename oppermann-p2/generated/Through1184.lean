import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1182
import FiveCheckpoint1184
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1184

def initial : PackedState := FiveCheckpoint1182.packed
def ending : PackedState := FiveCheckpoint1184.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1182 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1182.bin"
def caps1183 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1183.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1182 => caps1182.check s
  | 1183 => caps1183.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1182 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1184
