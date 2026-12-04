import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1710
import FiveCheckpoint1712
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1712

def initial : PackedState := FiveCheckpoint1710.packed
def ending : PackedState := FiveCheckpoint1712.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1710 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1710.bin"
def caps1711 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1711.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1710 => caps1710.check s
  | 1711 => caps1711.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1710 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1712
