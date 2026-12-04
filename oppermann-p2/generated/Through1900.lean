import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1898
import FiveCheckpoint1900
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1900

def initial : PackedState := FiveCheckpoint1898.packed
def ending : PackedState := FiveCheckpoint1900.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1898 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1898.bin"
def caps1899 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1899.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1898 => caps1898.check s
  | 1899 => caps1899.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1898 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1900
