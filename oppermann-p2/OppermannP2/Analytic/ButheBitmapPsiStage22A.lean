import OppermannP2.Analytic.ButheBitmapPsiStage21

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiStage22AState bitmapPsiStage22AVerified
  after bitmapPsiStage21State bitmapPsiStage21Verified
  2097153 85901791979565759527 85901803330012089360 through 2621441
  slice 8192 row 512 fuel 2048

end OppermannP2.ButheTransfer
