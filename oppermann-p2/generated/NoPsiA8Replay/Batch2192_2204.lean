import NoPsiA8Replay.Batch2180_2192
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2192 through 2204 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2204.bin"
verifyA10NoPsiSlab row37 38,2193,2204,1772411942823 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
