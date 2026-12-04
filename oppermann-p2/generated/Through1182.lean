import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1180
import FiveCheckpoint1182
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1182

def initial : PackedState := FiveCheckpoint1180.packed
def ending : PackedState := FiveCheckpoint1182.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1180 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1180.bin"
def caps1181 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1181.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1180 => caps1180.check s
  | 1181 => caps1181.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1180 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1182
