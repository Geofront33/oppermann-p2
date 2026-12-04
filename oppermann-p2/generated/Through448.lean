import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through448

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-446.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-448.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps446 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/446.bin"
def caps447 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/447.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 446 => caps446.check s
  | 447 => caps447.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 446 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through448
