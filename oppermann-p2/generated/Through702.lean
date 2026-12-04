import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint700
import FiveCheckpoint702
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through702

def initial : PackedState := FiveCheckpoint700.packed
def ending : PackedState := FiveCheckpoint702.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps700 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/700.bin"
def caps701 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/701.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 700 => caps700.check s
  | 701 => caps701.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 700 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through702
