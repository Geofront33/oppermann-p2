import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through628

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-626.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-628.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps626 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/626.bin"
def caps627 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/627.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 626 => caps626.check s
  | 627 => caps627.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 626 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through628
