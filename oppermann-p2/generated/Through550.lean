import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through550

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-548.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-550.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps548 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/548.bin"
def caps549 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/549.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 548 => caps548.check s
  | 549 => caps549.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 548 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through550
