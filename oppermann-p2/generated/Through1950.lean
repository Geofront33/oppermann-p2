import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1948
import FiveCheckpoint1950
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1950

def initial : PackedState := FiveCheckpoint1948.packed
def ending : PackedState := FiveCheckpoint1950.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1948 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1948.bin"
def caps1949 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1949.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1948 => caps1948.check s
  | 1949 => caps1949.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1948 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1950
