import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint676
import FiveCheckpoint678
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through678

def initial : PackedState := FiveCheckpoint676.packed
def ending : PackedState := FiveCheckpoint678.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps676 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/676.bin"
def caps677 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/677.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 676 => caps676.check s
  | 677 => caps677.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 676 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through678
