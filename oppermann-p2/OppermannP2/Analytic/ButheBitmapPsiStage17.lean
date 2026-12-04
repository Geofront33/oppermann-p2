import OppermannP2.Analytic.ButheBitmapPsiStage17B

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStage bitmapPsiStage17State bitmapPsiStage17Verified
  after bitmapPsiStage17BState bitmapPsiStage17BVerified
  109229 131101 512 2048 4474387302583595845 4474397235210994828
  5369945316422602564 5369955339131062454 147 9

/-- The direct ψ bound through 131072, with real coverage below 131101. -/
theorem psiBand_direct_131072 : PsiBand 131072 0.81 := by
  intro x hx top
  exact bitmapPsiStage17Verified.2 x hx (top.trans_lt (by norm_num [bitmapPsiStage17State]))

end OppermannP2.ButheTransfer
