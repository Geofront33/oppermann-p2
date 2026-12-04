import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2414
import FiveCheckpoint2416
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2416

def initial : PackedState := FiveCheckpoint2414.packed
def ending : PackedState := FiveCheckpoint2416.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2414 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2414.bin"
def caps2415 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2415.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2414 => caps2414.check s
  | 2415 => caps2415.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2414 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2416
