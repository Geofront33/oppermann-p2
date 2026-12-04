import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through404

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-402.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-404.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps402 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/402.bin"
def caps403 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/403.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 402 => caps402.check s
  | 403 => caps403.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 402 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through404
