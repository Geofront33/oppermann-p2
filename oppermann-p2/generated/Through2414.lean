import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2412
import FiveCheckpoint2414
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2414

def initial : PackedState := FiveCheckpoint2412.packed
def ending : PackedState := FiveCheckpoint2414.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2412 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2412.bin"
def caps2413 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2413.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2412 => caps2412.check s
  | 2413 => caps2413.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2412 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2414
