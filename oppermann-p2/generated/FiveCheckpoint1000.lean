import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 659cfa3f327053b6a5952e149ebeb00140e7d45736fcc72e62f8a3f5d3b90e98 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1000.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1000.bin"
