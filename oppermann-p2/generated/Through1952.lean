import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1950
import FiveCheckpoint1952
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1952

def initial : PackedState := FiveCheckpoint1950.packed
def ending : PackedState := FiveCheckpoint1952.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1950 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1950.bin"
def caps1951 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1951.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1950 => caps1950.check s
  | 1951 => caps1951.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1950 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1952
