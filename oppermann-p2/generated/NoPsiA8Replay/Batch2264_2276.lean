import NoPsiA8Replay.Batch2252_2264
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2264 through 2272 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2272.bin"
replayA8NoPsiSnapshot 2272 through 2276 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2276.bin"
verifyA10NoPsiSlab row43 44,2265,2276,1810186942877 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
