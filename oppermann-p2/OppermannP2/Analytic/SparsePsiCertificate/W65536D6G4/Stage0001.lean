import OppermannP2.Analytic.ButheSparsePsiReplay

namespace OppermannP2.ButheTransfer

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

checkedSparsePsiTile sparsePsi0001_0 after segmentPsiStage22AState from segmentPsiStage22AVerified at 4195357 width 32768 depth 6
checkedSparsePsiTile sparsePsi0001_1 after sparsePsi0001_0 from sparsePsi0001_0_valid at 4228125 width 65536 depth 6
checkedSparsePsiTile sparsePsi0001_2 after sparsePsi0001_1 from sparsePsi0001_1_valid at 4293661 width 65536 depth 6
checkedSparsePsiTile sparsePsi0001_3 after sparsePsi0001_2 from sparsePsi0001_2_valid at 4359197 width 65536 depth 6

end OppermannP2.ButheTransfer
