import NoPsiA8Replay.Batch3622_3641
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3641 through 3648 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3648.bin"
replayA8NoPsiSnapshot 3648 through 3660 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3660.bin"
verifyA10NoPsiSlab row132 133,3642,3660,1786408918043 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
