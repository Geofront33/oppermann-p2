import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint906
import FiveCheckpoint908
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through908

def initial : PackedState := FiveCheckpoint906.packed
def ending : PackedState := FiveCheckpoint908.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps906 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/906.bin"
def caps907 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/907.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 906 => caps906.check s
  | 907 => caps907.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 906 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through908
