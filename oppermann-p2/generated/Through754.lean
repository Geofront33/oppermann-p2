import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint752
import FiveCheckpoint754
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through754

def initial : PackedState := FiveCheckpoint752.packed
def ending : PackedState := FiveCheckpoint754.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps752 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/752.bin"
def caps753 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/753.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 752 => caps752.check s
  | 753 => caps753.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 752 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through754
