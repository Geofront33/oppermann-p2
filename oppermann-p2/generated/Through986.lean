import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint984
import FiveCheckpoint986
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through986

def initial : PackedState := FiveCheckpoint984.packed
def ending : PackedState := FiveCheckpoint986.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps984 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/984.bin"
def caps985 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/985.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 984 => caps984.check s
  | 985 => caps985.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 984 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through986
