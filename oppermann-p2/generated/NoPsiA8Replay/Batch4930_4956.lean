import NoPsiA8Replay.Batch4928_4930
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4930 through 4944 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4944.bin"
replayA8NoPsiSnapshot 4944 through 4956 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4956.bin"
verifyA10NoPsiSlab row190 191,4931,4956,1758288090278 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
