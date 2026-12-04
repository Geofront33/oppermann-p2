import NoPsiA8Replay.Batch5034_5056
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5056 through 5060 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5060.bin"
verifyA10NoPsiSlab row194 195,5035,5060,1785283701708 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
