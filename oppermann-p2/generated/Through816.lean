import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint814
import FiveCheckpoint816
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through816

def initial : PackedState := FiveCheckpoint814.packed
def ending : PackedState := FiveCheckpoint816.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps814 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/814.bin"
def caps815 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/815.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 814 => caps814.check s
  | 815 => caps815.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 814 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through816
