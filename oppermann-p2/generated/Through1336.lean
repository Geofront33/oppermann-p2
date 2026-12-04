import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1334
import FiveCheckpoint1336
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1336

def initial : PackedState := FiveCheckpoint1334.packed
def ending : PackedState := FiveCheckpoint1336.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1334 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1334.bin"
def caps1335 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1335.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1334 => caps1334.check s
  | 1335 => caps1335.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1334 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1336
