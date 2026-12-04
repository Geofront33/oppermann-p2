import OppermannP2.Analytic.ButheBitmapPsiStage22C

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiStage22State bitmapPsiStage22Verified
  after bitmapPsiStage22CState bitmapPsiStage22CVerified
  3670017 150299630729435234555 150299642432285739028 through 4194305
  slice 8192 row 512 fuel 2048

/-- Direct verification of the first signed ψ bound through 2^22. -/
theorem psiBand_direct_4194304 : PsiBand 4194304 0.81 := by
  intro x hx hi
  exact bitmapPsiStage22Verified.2 x hx (hi.trans_lt (by norm_num [bitmapPsiStage22State]))

end OppermannP2.ButheTransfer
