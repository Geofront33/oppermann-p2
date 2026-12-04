import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1960
import FiveCheckpoint1962
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1962

def initial : PackedState := FiveCheckpoint1960.packed
def ending : PackedState := FiveCheckpoint1962.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1960 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1960.bin"
def caps1961 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1961.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1960 => caps1960.check s
  | 1961 => caps1961.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1960 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1962
