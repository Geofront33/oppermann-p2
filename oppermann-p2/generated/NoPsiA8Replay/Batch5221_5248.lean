import NoPsiA8Replay.Batch5216_5221
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5221 through 5232 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5232.bin"
replayA8NoPsiSnapshot 5232 through 5248 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5248.bin"
verifyA10NoPsiSlab row201 202,5222,5248,1782168062533 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
