import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 61f710fc6f4a6e80ae048625ebbb57fc40f40881c32ff24ebf3aa12b6d40ec1f -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint768.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-768.bin"
