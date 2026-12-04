import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1802
import FiveCheckpoint1804
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1804

def initial : PackedState := FiveCheckpoint1802.packed
def ending : PackedState := FiveCheckpoint1804.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1802 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1802.bin"
def caps1803 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1803.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1802 => caps1802.check s
  | 1803 => caps1803.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1802 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1804
