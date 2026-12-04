import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint770
import FiveCheckpoint772
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through772

def initial : PackedState := FiveCheckpoint770.packed
def ending : PackedState := FiveCheckpoint772.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps770 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/770.bin"
def caps771 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/771.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 770 => caps770.check s
  | 771 => caps771.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 770 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through772
