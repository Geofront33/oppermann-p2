import NoPsiA8Replay.Batch3026_3042
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3042 through 3056 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3056.bin"
replayA8NoPsiSnapshot 3056 through 3058 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3058.bin"
verifyA10NoPsiSlab row98 99,3043,3058,1788729194214 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
