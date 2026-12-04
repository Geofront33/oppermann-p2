import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1184
import FiveCheckpoint1186
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1186

def initial : PackedState := FiveCheckpoint1184.packed
def ending : PackedState := FiveCheckpoint1186.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1184 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1184.bin"
def caps1185 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1185.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1184 => caps1184.check s
  | 1185 => caps1185.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1184 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1186
