import OppermannP2.Analytic.ButheBitmapPsiStage21A

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiStage21State bitmapPsiStage21Verified
  after bitmapPsiStage21AState bitmapPsiStage21AVerified
  1572865 64429949688150870464 64429960899920582719 through 2097153
  slice 8192 row 512 fuel 2048

/-- Direct verification of the first signed ψ bound through 2^21. -/
theorem psiBand_direct_2097152 : PsiBand 2097152 0.81 := by
  intro x hx hi
  exact bitmapPsiStage21Verified.2 x hx (hi.trans_lt (by norm_num [bitmapPsiStage21State]))

end OppermannP2.ButheTransfer
