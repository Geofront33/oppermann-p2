import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 be021ea69b70d5aa4aadf1152d057661037e46c93d731b8ebe4a46b012200074 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint914.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-914.bin"
