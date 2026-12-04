import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1820
import FiveCheckpoint1822
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1822

def initial : PackedState := FiveCheckpoint1820.packed
def ending : PackedState := FiveCheckpoint1822.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1820 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1820.bin"
def caps1821 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1821.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1820 => caps1820.check s
  | 1821 => caps1821.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1820 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1822
