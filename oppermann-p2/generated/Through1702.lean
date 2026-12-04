import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1700
import FiveCheckpoint1702
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1702

def initial : PackedState := FiveCheckpoint1700.packed
def ending : PackedState := FiveCheckpoint1702.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1700 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1700.bin"
def caps1701 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1701.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1700 => caps1700.check s
  | 1701 => caps1701.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1700 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1702
