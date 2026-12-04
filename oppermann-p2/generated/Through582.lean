import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through582

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-580.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-582.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps580 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/580.bin"
def caps581 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/581.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 580 => caps580.check s
  | 581 => caps581.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 580 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through582
