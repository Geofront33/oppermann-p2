import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through262

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-260.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-262.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps260 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/260.bin"
def caps261 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/261.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 260 => caps260.check s
  | 261 => caps261.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 260 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through262
