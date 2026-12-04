import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1836
import FiveCheckpoint1838
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1838

def initial : PackedState := FiveCheckpoint1836.packed
def ending : PackedState := FiveCheckpoint1838.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1836 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1836.bin"
def caps1837 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1837.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1836 => caps1836.check s
  | 1837 => caps1837.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1836 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1838
