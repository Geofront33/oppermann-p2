import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint976
import FiveCheckpoint978
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through978

def initial : PackedState := FiveCheckpoint976.packed
def ending : PackedState := FiveCheckpoint978.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps976 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/976.bin"
def caps977 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/977.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 976 => caps976.check s
  | 977 => caps977.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 976 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through978
