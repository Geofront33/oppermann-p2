import NoPsiA8Replay.Batch3472_3490
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3490 through 3504 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3504.bin"
replayA8NoPsiSnapshot 3504 through 3508 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3508.bin"
verifyA10NoPsiSlab row124 125,3491,3508,1803854247028 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
