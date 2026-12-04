import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 014bc30c6cb04ccd13507d6f2a4e64b7520f192b72ab94c027a6e365842a5f3a -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint840.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-840.bin"
