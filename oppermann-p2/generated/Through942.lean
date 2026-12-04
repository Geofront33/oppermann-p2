import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint940
import FiveCheckpoint942
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through942

def initial : PackedState := FiveCheckpoint940.packed
def ending : PackedState := FiveCheckpoint942.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps940 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/940.bin"
def caps941 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/941.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 940 => caps940.check s
  | 941 => caps941.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 940 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through942
