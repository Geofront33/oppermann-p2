import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1018
import FiveCheckpoint1020
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1020

def initial : PackedState := FiveCheckpoint1018.packed
def ending : PackedState := FiveCheckpoint1020.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1018 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1018.bin"
def caps1019 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1019.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1018 => caps1018.check s
  | 1019 => caps1019.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1018 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1020
