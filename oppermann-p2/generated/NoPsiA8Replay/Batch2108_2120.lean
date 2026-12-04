import NoPsiA8Replay.Batch2096_2108
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2108 through 2112 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2112.bin"
replayA8NoPsiSnapshot 2112 through 2120 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2120.bin"
verifyA10NoPsiSlab row30 31,2109,2120,1725326214251 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
