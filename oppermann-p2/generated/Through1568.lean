import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1566
import FiveCheckpoint1568
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1568

def initial : PackedState := FiveCheckpoint1566.packed
def ending : PackedState := FiveCheckpoint1568.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1566 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1566.bin"
def caps1567 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1567.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1566 => caps1566.check s
  | 1567 => caps1567.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1566 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1568
