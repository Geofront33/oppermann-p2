import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2126
import FiveCheckpoint2128
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2128

def initial : PackedState := FiveCheckpoint2126.packed
def ending : PackedState := FiveCheckpoint2128.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2126 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2126.bin"
def caps2127 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2127.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2126 => caps2126.check s
  | 2127 => caps2127.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2126 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2128
