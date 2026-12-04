import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint696
import FiveCheckpoint698
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through698

def initial : PackedState := FiveCheckpoint696.packed
def ending : PackedState := FiveCheckpoint698.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps696 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/696.bin"
def caps697 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/697.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 696 => caps696.check s
  | 697 => caps697.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 696 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through698
