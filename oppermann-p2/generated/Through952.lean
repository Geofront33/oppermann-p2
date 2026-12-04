import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint950
import FiveCheckpoint952
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through952

def initial : PackedState := FiveCheckpoint950.packed
def ending : PackedState := FiveCheckpoint952.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps950 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/950.bin"
def caps951 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/951.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 950 => caps950.check s
  | 951 => caps951.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 950 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through952
