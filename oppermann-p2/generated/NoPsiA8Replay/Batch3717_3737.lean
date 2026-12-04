import NoPsiA8Replay.Batch3698_3717
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3717 through 3728 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3728.bin"
replayA8NoPsiSnapshot 3728 through 3737 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3737.bin"
verifyA10NoPsiSlab row136 137,3718,3737,1743861249851 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
