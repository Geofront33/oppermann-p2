import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through308

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-306.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-308.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps306 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/306.bin"
def caps307 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/307.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 306 => caps306.check s
  | 307 => caps307.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 306 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through308
