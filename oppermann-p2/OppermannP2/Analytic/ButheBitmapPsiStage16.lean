import OppermannP2.Analytic.ButheBitmapPsiStaging

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStage bitmapPsiStage16State bitmapPsiStage16Verified
  after bitmapPsiTrancheState bitmapPsiTrancheVerified
  32771 65537 512 2048 1341325481681986997 1341334836229119354
  2681953182468618686 2681962881809357782 362 15

/-- The direct ψ bound through (2^{16}), with real coverage below 65537. -/
theorem psiBand_direct_65536 : PsiBand 65536 0.81 := by
  intro x hx top
  exact bitmapPsiStage16Verified.2 x hx (top.trans_lt (by norm_num [bitmapPsiStage16State]))

end OppermannP2.ButheTransfer
