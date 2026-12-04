import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1300
import FiveCheckpoint1302
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1302

def initial : PackedState := FiveCheckpoint1300.packed
def ending : PackedState := FiveCheckpoint1302.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1300 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1300.bin"
def caps1301 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1301.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1300 => caps1300.check s
  | 1301 => caps1301.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1300 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1302
