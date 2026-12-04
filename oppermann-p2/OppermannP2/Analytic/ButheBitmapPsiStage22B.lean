import OppermannP2.Analytic.ButheBitmapPsiStage22A

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiStage22BState bitmapPsiStage22BVerified
  after bitmapPsiStage22AState bitmapPsiStage22AVerified
  2621441 107362350496167400179 107362361988299457753 through 3145729
  slice 8192 row 512 fuel 2048

end OppermannP2.ButheTransfer
