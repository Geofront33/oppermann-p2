import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1100
import FiveCheckpoint1102
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1102

def initial : PackedState := FiveCheckpoint1100.packed
def ending : PackedState := FiveCheckpoint1102.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1100 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1100.bin"
def caps1101 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1101.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1100 => caps1100.check s
  | 1101 => caps1101.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1100 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1102
