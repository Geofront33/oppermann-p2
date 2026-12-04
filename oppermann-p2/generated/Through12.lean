import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through12

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-8.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-12.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-0.bin"
def caps8 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/8.bin"
def caps9 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/9.bin"
def caps10 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/10.bin"
def caps11 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/11.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 8 => caps8.check s
  | 9 => caps9.check s
  | 10 => caps10.check s
  | 11 => caps11.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 8 4 initial) against ending
#print axioms replay

end FivePackedReplay.Through12
