import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1250
import FiveCheckpoint1252
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1252

def initial : PackedState := FiveCheckpoint1250.packed
def ending : PackedState := FiveCheckpoint1252.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1250 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1250.bin"
def caps1251 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1251.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1250 => caps1250.check s
  | 1251 => caps1251.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1250 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1252
