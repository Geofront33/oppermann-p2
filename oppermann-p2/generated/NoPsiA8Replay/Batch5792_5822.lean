import NoPsiA8Replay.Batch5762_5792
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5792 through 5808 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5808.bin"
replayA8NoPsiSnapshot 5808 through 5822 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5822.bin"
verifyA10NoPsiSlab row221 222,5793,5822,1777563204765 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
