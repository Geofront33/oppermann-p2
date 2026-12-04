import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 eafff30acd2fc59936b7326f463f72441db95e9ca4d029c48dcd886637d38189 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1970.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1970.bin"
