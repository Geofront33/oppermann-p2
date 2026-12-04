import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint840
import FiveCheckpoint842
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through842

def initial : PackedState := FiveCheckpoint840.packed
def ending : PackedState := FiveCheckpoint842.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps840 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/840.bin"
def caps841 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/841.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 840 => caps840.check s
  | 841 => caps841.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 840 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through842
