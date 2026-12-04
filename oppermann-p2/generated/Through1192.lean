import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1190
import FiveCheckpoint1192
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1192

def initial : PackedState := FiveCheckpoint1190.packed
def ending : PackedState := FiveCheckpoint1192.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1190 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1190.bin"
def caps1191 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1191.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1190 => caps1190.check s
  | 1191 => caps1191.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1190 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1192
