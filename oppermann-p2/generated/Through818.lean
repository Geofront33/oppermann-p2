import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint816
import FiveCheckpoint818
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through818

def initial : PackedState := FiveCheckpoint816.packed
def ending : PackedState := FiveCheckpoint818.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps816 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/816.bin"
def caps817 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/817.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 816 => caps816.check s
  | 817 => caps817.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 816 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through818
