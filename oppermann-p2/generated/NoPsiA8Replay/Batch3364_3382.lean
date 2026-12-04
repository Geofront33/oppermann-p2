import NoPsiA8Replay.Batch3346_3364
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3364 through 3376 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3376.bin"
replayA8NoPsiSnapshot 3376 through 3382 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3382.bin"
verifyA10NoPsiSlab row117 118,3365,3382,1757900003213 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
