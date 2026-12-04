import NoPsiA8Replay.Batch3242_3259
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3259 through 3264 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3264.bin"
replayA8NoPsiSnapshot 3264 through 3276 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3276.bin"
verifyA10NoPsiSlab row111 112,3260,3276,1794898675820 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
