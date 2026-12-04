import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through584

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-582.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-584.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps582 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/582.bin"
def caps583 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/583.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 582 => caps582.check s
  | 583 => caps583.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 582 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through584
