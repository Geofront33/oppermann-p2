import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint982
import FiveCheckpoint984
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through984

def initial : PackedState := FiveCheckpoint982.packed
def ending : PackedState := FiveCheckpoint984.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps982 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/982.bin"
def caps983 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/983.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 982 => caps982.check s
  | 983 => caps983.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 982 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through984
