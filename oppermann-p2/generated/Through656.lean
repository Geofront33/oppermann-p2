import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through656

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-654.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-656.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps654 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/654.bin"
def caps655 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/655.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 654 => caps654.check s
  | 655 => caps655.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 654 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through656
