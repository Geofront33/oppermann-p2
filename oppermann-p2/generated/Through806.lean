import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint804
import FiveCheckpoint806
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through806

def initial : PackedState := FiveCheckpoint804.packed
def ending : PackedState := FiveCheckpoint806.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps804 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/804.bin"
def caps805 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/805.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 804 => caps804.check s
  | 805 => caps805.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 804 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through806
