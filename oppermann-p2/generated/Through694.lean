import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint692
import FiveCheckpoint694
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through694

def initial : PackedState := FiveCheckpoint692.packed
def ending : PackedState := FiveCheckpoint694.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps692 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/692.bin"
def caps693 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/693.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 692 => caps692.check s
  | 693 => caps693.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 692 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through694
