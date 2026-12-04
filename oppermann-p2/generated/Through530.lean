import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through530

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-528.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-530.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps528 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/528.bin"
def caps529 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/529.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 528 => caps528.check s
  | 529 => caps529.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 528 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through530
