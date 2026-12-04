import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1186
import FiveCheckpoint1188
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1188

def initial : PackedState := FiveCheckpoint1186.packed
def ending : PackedState := FiveCheckpoint1188.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1186 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1186.bin"
def caps1187 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1187.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1186 => caps1186.check s
  | 1187 => caps1187.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1186 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1188
