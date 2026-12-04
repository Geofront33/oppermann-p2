import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint850
import FiveCheckpoint852
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through852

def initial : PackedState := FiveCheckpoint850.packed
def ending : PackedState := FiveCheckpoint852.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps850 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/850.bin"
def caps851 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/851.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 850 => caps850.check s
  | 851 => caps851.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 850 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through852
