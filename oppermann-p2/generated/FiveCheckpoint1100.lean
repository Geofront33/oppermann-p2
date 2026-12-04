import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 2e35b0961d7b7928bbb364ae5ed2f4f536118cae49b62eac84c553e0c1b33193 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1100.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1100.bin"
