import NoPsiA8Replay.Batch3777_3797
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3797 through 3808 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3808.bin"
replayA8NoPsiSnapshot 3808 through 3817 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3817.bin"
verifyA10NoPsiSlab row140 141,3798,3817,1771860865851 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
