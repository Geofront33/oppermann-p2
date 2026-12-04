import NoPsiA8Replay.Batch3857_3877
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3877 through 3888 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3888.bin"
replayA8NoPsiSnapshot 3888 through 3897 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3897.bin"
verifyA10NoPsiSlab row144 145,3878,3897,1797884890102 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
