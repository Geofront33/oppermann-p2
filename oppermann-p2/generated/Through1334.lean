import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1332
import FiveCheckpoint1334
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1334

def initial : PackedState := FiveCheckpoint1332.packed
def ending : PackedState := FiveCheckpoint1334.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1332 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1332.bin"
def caps1333 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1333.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1332 => caps1332.check s
  | 1333 => caps1333.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1332 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1334
