import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1818
import FiveCheckpoint1820
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1820

def initial : PackedState := FiveCheckpoint1818.packed
def ending : PackedState := FiveCheckpoint1820.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1818 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1818.bin"
def caps1819 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1819.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1818 => caps1818.check s
  | 1819 => caps1819.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1818 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1820
