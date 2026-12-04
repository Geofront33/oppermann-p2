import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 5c27f7904f99481fbc6dc46d96c12ff9b017a0e94d8158e09a212fa6673527d8 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1128.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1128.bin"
