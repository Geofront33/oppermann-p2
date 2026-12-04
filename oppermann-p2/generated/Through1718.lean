import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1716
import FiveCheckpoint1718
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1718

def initial : PackedState := FiveCheckpoint1716.packed
def ending : PackedState := FiveCheckpoint1718.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1716 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1716.bin"
def caps1717 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1717.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1716 => caps1716.check s
  | 1717 => caps1717.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1716 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1718
