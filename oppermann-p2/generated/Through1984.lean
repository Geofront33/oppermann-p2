import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1982
import FiveCheckpoint1984
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1984

def initial : PackedState := FiveCheckpoint1982.packed
def ending : PackedState := FiveCheckpoint1984.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1982 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1982.bin"
def caps1983 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1983.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1982 => caps1982.check s
  | 1983 => caps1983.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1982 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1984
