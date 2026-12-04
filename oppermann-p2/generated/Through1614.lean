import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1612
import FiveCheckpoint1614
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1614

def initial : PackedState := FiveCheckpoint1612.packed
def ending : PackedState := FiveCheckpoint1614.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1612 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1612.bin"
def caps1613 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1613.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1612 => caps1612.check s
  | 1613 => caps1613.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1612 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1614
