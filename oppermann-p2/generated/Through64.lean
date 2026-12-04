import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through64

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-60.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-64.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-0.bin"
def caps60 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/60.bin"
def caps61 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/61.bin"
def caps62 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/62.bin"
def caps63 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/63.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 60 => caps60.check s
  | 61 => caps61.check s
  | 62 => caps62.check s
  | 63 => caps63.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 60 4 initial) against ending
#print axioms replay

end FivePackedReplay.Through64
