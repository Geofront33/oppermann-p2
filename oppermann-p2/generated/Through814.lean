import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint812
import FiveCheckpoint814
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through814

def initial : PackedState := FiveCheckpoint812.packed
def ending : PackedState := FiveCheckpoint814.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps812 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/812.bin"
def caps813 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/813.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 812 => caps812.check s
  | 813 => caps813.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 812 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through814
