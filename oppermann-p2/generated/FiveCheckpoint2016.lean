import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 b8b262ea7897d81420667b76af589f8ec32c3181c3e4b1872dc50eda7eecdcb1 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint2016.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-2016.bin"
