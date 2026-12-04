import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1142
import FiveCheckpoint1144
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1144

def initial : PackedState := FiveCheckpoint1142.packed
def ending : PackedState := FiveCheckpoint1144.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1142 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1142.bin"
def caps1143 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1143.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1142 => caps1142.check s
  | 1143 => caps1143.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1142 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1144
