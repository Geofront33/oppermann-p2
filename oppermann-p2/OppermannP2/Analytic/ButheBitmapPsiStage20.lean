import OppermannP2.Analytic.ButheBitmapPsiStage19

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiStage20State bitmapPsiStage20Verified
  after bitmapPsiStage19State bitmapPsiStage19Verified
  524289 21482462929246022024 21482473569019819674 through 1048577
  slice 8192 row 512 fuel 2048

/-- Direct verification of the first signed ψ bound through 2^20. -/
theorem psiBand_direct_1048576 : PsiBand 1048576 0.81 := by
  intro x hx hi
  exact bitmapPsiStage20Verified.2 x hx (hi.trans_lt (by norm_num [bitmapPsiStage20State]))

end OppermannP2.ButheTransfer
