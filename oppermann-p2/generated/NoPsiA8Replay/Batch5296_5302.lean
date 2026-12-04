import NoPsiA8Replay.Batch5275_5296
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5296 through 5302 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5302.bin"
verifyA10NoPsiSlab row203 204,5276,5302,1795400922034 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
