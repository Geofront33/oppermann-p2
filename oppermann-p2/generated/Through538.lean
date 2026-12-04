import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through538

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-536.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-538.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps536 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/536.bin"
def caps537 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/537.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 536 => caps536.check s
  | 537 => caps537.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 536 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through538
