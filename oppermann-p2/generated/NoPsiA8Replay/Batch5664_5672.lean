import NoPsiA8Replay.Batch5643_5664
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5664 through 5672 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5672.bin"
verifyA10NoPsiSlab row216 217,5644,5672,1788142480174 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
