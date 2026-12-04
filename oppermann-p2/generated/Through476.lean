import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through476

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-474.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-476.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps474 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/474.bin"
def caps475 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/475.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 474 => caps474.check s
  | 475 => caps475.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 474 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through476
