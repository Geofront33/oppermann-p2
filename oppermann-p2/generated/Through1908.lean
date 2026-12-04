import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1906
import FiveCheckpoint1908
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1908

def initial : PackedState := FiveCheckpoint1906.packed
def ending : PackedState := FiveCheckpoint1908.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1906 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1906.bin"
def caps1907 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1907.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1906 => caps1906.check s
  | 1907 => caps1907.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1906 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1908
