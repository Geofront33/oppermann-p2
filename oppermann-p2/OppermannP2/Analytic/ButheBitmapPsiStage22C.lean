import OppermannP2.Analytic.ButheBitmapPsiStage22B

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

checkedPsiStages bitmapPsiStage22CState bitmapPsiStage22CVerified
  after bitmapPsiStage22BState bitmapPsiStage22BVerified
  3145729 128836780168085453234 128836791773894174917 through 3670017
  slice 8192 row 512 fuel 2048

end OppermannP2.ButheTransfer
