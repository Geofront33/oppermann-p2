import OppermannP2.Analytic.ButheBitmapPsiStage20

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiStage21AState bitmapPsiStage21AVerified
  after bitmapPsiStage20State bitmapPsiStage20Verified
  1048577 42943704381471192821 42943715383814505000 through 1572865
  slice 8192 row 512 fuel 2048

/-- Direct verification of the first signed ψ bound through 3·2^19. -/
theorem psiBand_direct_1572864 : PsiBand 1572864 0.81 := by
  intro x hx hi
  exact bitmapPsiStage21AVerified.2 x hx (hi.trans_lt (by norm_num [bitmapPsiStage21AState]))

end OppermannP2.ButheTransfer
