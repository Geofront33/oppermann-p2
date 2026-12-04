import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1124
import FiveCheckpoint1126
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1126

def initial : PackedState := FiveCheckpoint1124.packed
def ending : PackedState := FiveCheckpoint1126.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1124 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1124.bin"
def caps1125 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1125.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1124 => caps1124.check s
  | 1125 => caps1125.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1124 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1126
