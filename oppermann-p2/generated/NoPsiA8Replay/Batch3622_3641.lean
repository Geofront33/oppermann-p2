import NoPsiA8Replay.Batch3603_3622
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3622 through 3632 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3632.bin"
replayA8NoPsiSnapshot 3632 through 3641 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3641.bin"
verifyA10NoPsiSlab row131 132,3623,3641,1780288964497 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
