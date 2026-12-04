import OppermannP2.Analytic.ButheBitmapPsiMultiStage
import OppermannP2.Analytic.ButheBitmapPsiStage18

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiMultiPilotState bitmapPsiMultiPilotVerified
  after bitmapPsiStage18State bitmapPsiStage18Verified
  262147 10733456464592553720 10733466826149999316 through 286723
  slice 8192 row 512 fuel 2048

/-- The three automatically generated segments certify ψ through 286720. -/
theorem psiBand_direct_286720 : PsiBand 286720 0.81 := by
  intro x hx hi
  exact bitmapPsiMultiPilotVerified.2 x hx (hi.trans_lt (by norm_num [bitmapPsiMultiPilotState]))

end OppermannP2.ButheTransfer
