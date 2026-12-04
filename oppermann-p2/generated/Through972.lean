import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint970
import FiveCheckpoint972
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through972

def initial : PackedState := FiveCheckpoint970.packed
def ending : PackedState := FiveCheckpoint972.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps970 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/970.bin"
def caps971 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/971.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 970 => caps970.check s
  | 971 => caps971.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 970 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through972
