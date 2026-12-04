import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through630

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-628.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-630.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps628 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/628.bin"
def caps629 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/629.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 628 => caps628.check s
  | 629 => caps629.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 628 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through630
