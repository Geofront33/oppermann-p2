import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint750
import FiveCheckpoint752
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through752

def initial : PackedState := FiveCheckpoint750.packed
def ending : PackedState := FiveCheckpoint752.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps750 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/750.bin"
def caps751 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/751.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 750 => caps750.check s
  | 751 => caps751.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 750 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through752
