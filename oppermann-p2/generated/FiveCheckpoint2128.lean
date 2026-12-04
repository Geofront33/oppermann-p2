import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 ad76183e03b59c32622d68049a1ef792b8d9425eb787d6b85b73db2b256dc534 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint2128.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-2128.bin"
