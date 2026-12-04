import NoPsiA8Replay.Batch3797_3817
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3817 through 3824 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3824.bin"
replayA8NoPsiSnapshot 3824 through 3837 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3837.bin"
verifyA10NoPsiSlab row141 142,3818,3837,1778890884558 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
