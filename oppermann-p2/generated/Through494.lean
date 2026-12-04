import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through494

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-492.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-494.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps492 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/492.bin"
def caps493 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/493.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 492 => caps492.check s
  | 493 => caps493.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 492 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through494
