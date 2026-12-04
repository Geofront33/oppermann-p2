import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1174
import FiveCheckpoint1176
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1176

def initial : PackedState := FiveCheckpoint1174.packed
def ending : PackedState := FiveCheckpoint1176.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1174 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1174.bin"
def caps1175 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1175.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1174 => caps1174.check s
  | 1175 => caps1175.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1174 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1176
