import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 770c7f22cbdb3fdfe0b9f46510dd222c8dac45369133e636e6a573ff3c9787ba -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1024.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1024.bin"
