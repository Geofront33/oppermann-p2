import OppermannP2.Analytic.ButheBitmapPsiStage18E

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStage bitmapPsiStage18State bitmapPsiStage18Verified
  after bitmapPsiStage18EState bitmapPsiStage18EVerified
  240302 262147 512 2048 9839658447841603206 9839668768989445281
  10733456464592553720 10733466826149999316 92 5

/-- The direct ψ bound through 262144, with real coverage below 262147. -/
theorem psiBand_direct_262144 : PsiBand 262144 0.81 := by
  intro x hx top
  exact bitmapPsiStage18Verified.2 x hx (top.trans_lt (by norm_num [bitmapPsiStage18State]))

end OppermannP2.ButheTransfer
