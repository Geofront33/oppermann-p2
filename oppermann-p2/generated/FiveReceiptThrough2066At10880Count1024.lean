import FiveObservedThrough2066

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveReceiptThrough2066At10880Count1024

theorem bounded : Receipt38.checkStageBefore 10880 1024 2066 = true := fiveReceiptTrue%

theorem checked : Receipt38.checkLimits FiveObservedThrough2066.limits 10880 1024 = true := fiveReceiptTrue%

end FiveReceiptThrough2066At10880Count1024
