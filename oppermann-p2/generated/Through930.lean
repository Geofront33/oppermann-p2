import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint928
import FiveCheckpoint930
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through930

def initial : PackedState := FiveCheckpoint928.packed
def ending : PackedState := FiveCheckpoint930.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps928 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/928.bin"
def caps929 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/929.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 928 => caps928.check s
  | 929 => caps929.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 928 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through930
