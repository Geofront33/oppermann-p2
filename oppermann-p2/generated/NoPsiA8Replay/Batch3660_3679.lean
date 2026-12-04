import NoPsiA8Replay.Batch3641_3660
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3660 through 3664 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3664.bin"
replayA8NoPsiSnapshot 3664 through 3679 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3679.bin"
verifyA10NoPsiSlab row133 134,3661,3679,1792534127979 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
