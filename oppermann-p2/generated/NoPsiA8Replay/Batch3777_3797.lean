import NoPsiA8Replay.Batch3776_3777
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3777 through 3792 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3792.bin"
replayA8NoPsiSnapshot 3792 through 3797 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3797.bin"
verifyA10NoPsiSlab row139 140,3778,3797,1764932525626 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
