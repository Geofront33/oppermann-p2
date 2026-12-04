import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through20

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-16.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-20.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-0.bin"
def caps16 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/16.bin"
def caps17 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/17.bin"
def caps18 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/18.bin"
def caps19 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/19.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 16 => caps16.check s
  | 17 => caps17.check s
  | 18 => caps18.check s
  | 19 => caps19.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 16 4 initial) against ending
#print axioms replay

end FivePackedReplay.Through20
