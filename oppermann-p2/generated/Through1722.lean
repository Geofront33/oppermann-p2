import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1720
import FiveCheckpoint1722
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1722

def initial : PackedState := FiveCheckpoint1720.packed
def ending : PackedState := FiveCheckpoint1722.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1720 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1720.bin"
def caps1721 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1721.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1720 => caps1720.check s
  | 1721 => caps1721.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1720 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1722
