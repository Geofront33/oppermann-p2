import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint802
import FiveCheckpoint804
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through804

def initial : PackedState := FiveCheckpoint802.packed
def ending : PackedState := FiveCheckpoint804.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps802 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/802.bin"
def caps803 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/803.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 802 => caps802.check s
  | 803 => caps803.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 802 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through804
