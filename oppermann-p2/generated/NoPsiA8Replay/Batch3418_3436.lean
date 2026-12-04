import NoPsiA8Replay.Batch3400_3418
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3418 through 3424 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3424.bin"
replayA8NoPsiSnapshot 3424 through 3436 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3436.bin"
verifyA10NoPsiSlab row120 121,3419,3436,1778700184052 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
