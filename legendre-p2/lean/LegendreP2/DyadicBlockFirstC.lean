module

public import LegendreP2.DyadicBlockCertificate

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.FirstC
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

checkDyadicBlock% 262,1061,88,152,5

end LegendreP2.DyadicBlockMachine.FirstC
