import NoPsiA8Replay.Batch3293_3310
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3310 through 3312 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3312.bin"
replayA8NoPsiSnapshot 3312 through 3328 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3328.bin"
verifyA10NoPsiSlab row114 115,3311,3328,1738375127531 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
