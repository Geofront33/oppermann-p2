import NoPsiA8Replay.Batch5944_5968
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5968 through 5975 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5975.bin"
verifyA10NoPsiSlab row226 227,5945,5975,1767953093378 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
