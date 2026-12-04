import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through608

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-606.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-608.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps606 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/606.bin"
def caps607 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/607.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 606 => caps606.check s
  | 607 => caps607.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 606 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through608
