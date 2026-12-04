import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1974
import FiveCheckpoint1976
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1976

def initial : PackedState := FiveCheckpoint1974.packed
def ending : PackedState := FiveCheckpoint1976.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1974 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1974.bin"
def caps1975 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1975.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1974 => caps1974.check s
  | 1975 => caps1975.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1974 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1976
