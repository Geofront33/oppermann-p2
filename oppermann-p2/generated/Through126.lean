import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through126

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-124.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-126.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps124 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/124.bin"
def caps125 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/125.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 124 => caps124.check s
  | 125 => caps125.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 124 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through126
