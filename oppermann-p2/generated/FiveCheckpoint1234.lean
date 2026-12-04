import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 5e16f3182a227eda864452415ebad99e423c9d22856468e96e9aa8a818dba66a -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1234.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1234.bin"
