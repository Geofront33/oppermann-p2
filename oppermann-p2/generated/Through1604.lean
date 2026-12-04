import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1602
import FiveCheckpoint1604
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1604

def initial : PackedState := FiveCheckpoint1602.packed
def ending : PackedState := FiveCheckpoint1604.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1602 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1602.bin"
def caps1603 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1603.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1602 => caps1602.check s
  | 1603 => caps1603.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1602 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1604
