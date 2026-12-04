import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1086
import FiveCheckpoint1088
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1088

def initial : PackedState := FiveCheckpoint1086.packed
def ending : PackedState := FiveCheckpoint1088.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1086 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1086.bin"
def caps1087 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1087.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1086 => caps1086.check s
  | 1087 => caps1087.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1086 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1088
