import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through632

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-630.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-632.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps630 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/630.bin"
def caps631 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/631.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 630 => caps630.check s
  | 631 => caps631.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 630 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through632
