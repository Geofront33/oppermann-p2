import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1210
import FiveCheckpoint1212
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1212

def initial : PackedState := FiveCheckpoint1210.packed
def ending : PackedState := FiveCheckpoint1212.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1210 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1210.bin"
def caps1211 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1211.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1210 => caps1210.check s
  | 1211 => caps1211.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1210 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1212
