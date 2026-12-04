import NoPsiA8Replay.Batch4879_4896
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4896 through 4904 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4904.bin"
verifyA10NoPsiSlab row188 189,4880,4904,1795984906305 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
