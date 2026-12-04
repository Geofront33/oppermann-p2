import NoPsiA8Replay.Batch4107_4128
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4128 through 4129 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4129.bin"
verifyA10NoPsiSlab row155 156,4108,4129,1745582705360 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
