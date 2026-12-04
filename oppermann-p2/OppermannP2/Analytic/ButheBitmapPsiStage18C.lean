import OppermannP2.Analytic.ButheBitmapPsiStage18B

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStage bitmapPsiStage18CState bitmapPsiStage18CVerified
  after bitmapPsiStage18BState bitmapPsiStage18BVerified
  174773 196613 512 2048 7155281627356155362 7155291794067088143
  8053707003038324185 8053717227737875446 120 7

/-- The direct ψ bound through 196608, with real coverage below 196613. -/
theorem psiBand_direct_196608 : PsiBand 196608 0.81 := by
  intro x hx top
  exact bitmapPsiStage18CVerified.2 x hx (top.trans_lt (by norm_num [bitmapPsiStage18CState]))

end OppermannP2.ButheTransfer
