import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint734
import FiveCheckpoint736
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through736

def initial : PackedState := FiveCheckpoint734.packed
def ending : PackedState := FiveCheckpoint736.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps734 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/734.bin"
def caps735 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/735.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 734 => caps734.check s
  | 735 => caps735.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 734 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through736
