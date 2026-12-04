import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1804
import FiveCheckpoint1806
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1806

def initial : PackedState := FiveCheckpoint1804.packed
def ending : PackedState := FiveCheckpoint1806.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1804 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1804.bin"
def caps1805 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1805.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1804 => caps1804.check s
  | 1805 => caps1805.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1804 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1806
