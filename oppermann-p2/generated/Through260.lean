import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through260

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-258.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-260.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps258 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/258.bin"
def caps259 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/259.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 258 => caps258.check s
  | 259 => caps259.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 258 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through260
