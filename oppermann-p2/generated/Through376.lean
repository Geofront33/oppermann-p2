import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through376

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-374.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-376.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps374 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/374.bin"
def caps375 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/375.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 374 => caps374.check s
  | 375 => caps375.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 374 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through376
