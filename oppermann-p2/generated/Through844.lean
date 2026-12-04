import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint842
import FiveCheckpoint844
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through844

def initial : PackedState := FiveCheckpoint842.packed
def ending : PackedState := FiveCheckpoint844.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps842 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/842.bin"
def caps843 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/843.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 842 => caps842.check s
  | 843 => caps843.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 842 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through844
