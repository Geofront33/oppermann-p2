import NoPsiA8Replay.Batch4397_4416
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4416 through 4420 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4420.bin"
verifyA10NoPsiSlab row168 169,4398,4420,1773325809736 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
