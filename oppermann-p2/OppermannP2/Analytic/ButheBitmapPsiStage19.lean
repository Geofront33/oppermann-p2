import OppermannP2.Analytic.ButheBitmapPsiMultiPilot

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiStage19State bitmapPsiStage19Verified
  after bitmapPsiMultiPilotState bitmapPsiMultiPilotVerified
  286723 11746041956386538206 11746052359560147277 through 524289
  slice 8192 row 512 fuel 2048

/-- Direct verification of the first signed ψ bound through 2^19. -/
theorem psiBand_direct_524288 : PsiBand 524288 0.81 := by
  intro x hx hi
  exact bitmapPsiStage19Verified.2 x hx (hi.trans_lt (by norm_num [bitmapPsiStage19State]))

end OppermannP2.ButheTransfer
