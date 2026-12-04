import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1116
import FiveCheckpoint1118
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1118

def initial : PackedState := FiveCheckpoint1116.packed
def ending : PackedState := FiveCheckpoint1118.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1116 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1116.bin"
def caps1117 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1117.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1116 => caps1116.check s
  | 1117 => caps1117.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1116 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1118
