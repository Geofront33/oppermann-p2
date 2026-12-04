import NoPsiA8Replay.Batch2648_2662
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2662 through 2672 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2672.bin"
replayA8NoPsiSnapshot 2672 through 2676 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2676.bin"
verifyA10NoPsiSlab row73 74,2663,2676,1802352576107 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
