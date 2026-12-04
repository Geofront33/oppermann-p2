import NoPsiA8Replay.Batch2120_2132
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2132 through 2144 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2144.bin"
verifyA10NoPsiSlab row32 33,2133,2144,1738470898149 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
