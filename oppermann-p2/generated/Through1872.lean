import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1870
import FiveCheckpoint1872
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1872

def initial : PackedState := FiveCheckpoint1870.packed
def ending : PackedState := FiveCheckpoint1872.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1870 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1870.bin"
def caps1871 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1871.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1870 => caps1870.check s
  | 1871 => caps1871.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1870 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1872
