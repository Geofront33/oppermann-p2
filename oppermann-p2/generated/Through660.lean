import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through660

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-658.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-660.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps658 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/658.bin"
def caps659 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/659.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 658 => caps658.check s
  | 659 => caps659.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 658 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through660
