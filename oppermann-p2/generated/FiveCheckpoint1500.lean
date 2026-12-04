import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 904c7808daf9f6ec7ea2bc6d0c4041540d98a20e4da30c0a209d08dce022b994 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1500.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1500.bin"
