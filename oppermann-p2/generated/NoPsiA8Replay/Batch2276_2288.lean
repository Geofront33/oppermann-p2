import NoPsiA8Replay.Batch2264_2276
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2276 through 2288 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2288.bin"
verifyA10NoPsiSlab row44 45,2277,2288,1818025429192 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
