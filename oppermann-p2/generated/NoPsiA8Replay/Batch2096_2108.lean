import NoPsiA8Replay.Batch2085_2096
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2096 through 2108 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2108.bin"
verifyA10NoPsiSlab row29 30,2097,2108,1716403790323 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
