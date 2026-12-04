import NoPsiA8Replay.Batch2132_2144
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2144 through 2156 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2156.bin"
verifyA10NoPsiSlab row33 34,2145,2156,1744962464221 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
