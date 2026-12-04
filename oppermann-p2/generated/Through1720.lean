import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1718
import FiveCheckpoint1720
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1720

def initial : PackedState := FiveCheckpoint1718.packed
def ending : PackedState := FiveCheckpoint1720.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1718 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1718.bin"
def caps1719 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1719.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1718 => caps1718.check s
  | 1719 => caps1719.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1718 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1720
