import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1518
import FiveCheckpoint1520
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1520

def initial : PackedState := FiveCheckpoint1518.packed
def ending : PackedState := FiveCheckpoint1520.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1518 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1518.bin"
def caps1519 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1519.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1518 => caps1518.check s
  | 1519 => caps1519.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1518 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1520
