import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1206
import FiveCheckpoint1208
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1208

def initial : PackedState := FiveCheckpoint1206.packed
def ending : PackedState := FiveCheckpoint1208.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1206 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1206.bin"
def caps1207 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1207.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1206 => caps1206.check s
  | 1207 => caps1207.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1206 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1208
