import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint832
import FiveCheckpoint834
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through834

def initial : PackedState := FiveCheckpoint832.packed
def ending : PackedState := FiveCheckpoint834.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps832 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/832.bin"
def caps833 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/833.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 832 => caps832.check s
  | 833 => caps833.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 832 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through834
