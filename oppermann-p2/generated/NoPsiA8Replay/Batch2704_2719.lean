import NoPsiA8Replay.Batch2690_2704
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2704 through 2719 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2719.bin"
verifyA10NoPsiSlab row76 77,2705,2719,1728542233082 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
