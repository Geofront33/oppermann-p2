import NoPsiA8Replay.Batch4305_4328
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4328 through 4336 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4336.bin"
replayA8NoPsiSnapshot 4336 through 4351 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4351.bin"
verifyA10NoPsiSlab row165 166,4329,4351,1753360006804 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
