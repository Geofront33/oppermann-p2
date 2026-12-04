import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint852
import FiveCheckpoint854
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through854

def initial : PackedState := FiveCheckpoint852.packed
def ending : PackedState := FiveCheckpoint854.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps852 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/852.bin"
def caps853 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/853.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 852 => caps852.check s
  | 853 => caps853.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 852 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through854
