import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through578

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-576.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-578.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps576 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/576.bin"
def caps577 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/577.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 576 => caps576.check s
  | 577 => caps577.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 576 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through578
