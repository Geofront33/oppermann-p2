import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint754
import FiveCheckpoint756
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through756

def initial : PackedState := FiveCheckpoint754.packed
def ending : PackedState := FiveCheckpoint756.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps754 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/754.bin"
def caps755 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/755.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 754 => caps754.check s
  | 755 => caps755.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 754 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through756
