import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through468

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-466.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-468.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps466 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/466.bin"
def caps467 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/467.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 466 => caps466.check s
  | 467 => caps467.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 466 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through468
