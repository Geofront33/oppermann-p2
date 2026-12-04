import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint954
import FiveCheckpoint956
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through956

def initial : PackedState := FiveCheckpoint954.packed
def ending : PackedState := FiveCheckpoint956.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps954 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/954.bin"
def caps955 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/955.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 954 => caps954.check s
  | 955 => caps955.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 954 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through956
